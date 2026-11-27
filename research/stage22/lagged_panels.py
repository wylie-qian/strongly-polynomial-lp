"""Delayed root debits with incremental panel preparation and two-frame replay."""

from bisect import bisect_right
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage22.panel_audit import down, run, separators


@dataclass(frozen=True)
class Record:
    exact: tuple
    lower: tuple
    cuts: tuple
    reference: tuple


@dataclass(frozen=True)
class GroupPanel:
    size: int
    lower: tuple
    cuts: tuple


class LaggedReplay:
    def __init__(self, bidders, groups, pairs, units, share, rate, fee, frames_per_probe):
        self.bidders, self.groups, self.pairs = bidders, groups, pairs
        self.units, self.share, self.rate, self.fee = units, share, rate, fee
        self.length = frames_per_probe
        self.stacks = [[] for _ in groups]
        self.frozen, self.pending, self.frames = {}, [], deque()
        self.counts = Counter()

    def compress(self, gid, size, prior, cuts):
        split = [separators(d, 3*size) for d in cuts]
        cells = defaultdict(list)
        for pos, j in enumerate(self.groups[gid]):
            x = self.bidders[j].point
            key = tuple(bisect_right(bucket, 2*(x[a]-x[b]))
                        for (a,b), bucket in zip(self.pairs,split))
            cells[key].append(pos)
        out = list(prior)
        for members in cells.values():
            low = down(min(prior[j] for j in members))
            for j in members:
                out[j] = low
        return GroupPanel(size, tuple(out), cuts)

    def build_group(self, gid):
        stack = self.stacks[gid]
        group = self.groups[gid]
        # At probe h+1 all information for these two iterations already exists.
        for time in (self.time-2, self.time-1):
            data = self.frozen[time]
            panel = self.compress(gid, 1, data.lower[group.start:group.stop], data.cuts[gid])
            while stack and stack[-1].size == panel.size:
                old = stack.pop()
                panel = self.compress(gid, 2*old.size,
                    tuple(a*b for a,b in zip(old.lower,panel.lower)),
                    tuple(a+b for a,b in zip(old.cuts,panel.cuts)))
            stack.append(panel)
        self.snapshot[group.start:group.stop] = [prod(p.lower[j] for p in stack) for j in range(len(group))]

    def begin(self, time):
        self.time, self.paid = time, 0
        assert not self.pending
        if time >= 3 and time % 2:
            self.snapshot = self.units.copy()
            self.group_cursor = 0
            assert not self.frames
        elif time >= 4:
            assert tuple(self.snapshot) == self.frozen[time-2].reference
            self.active, self.parked = self.snapshot.copy(), []
            assert len(self.frames) == self.length

    def split(self):
        self.pending.append(None)

    def replay(self, frame):
        for action in frame:
            if action is None:
                self.parked.append([(1-self.share)*w for w in self.active])
                self.active = [self.share*w for w in self.active]
            else:
                old = self.parked.pop()
                self.active = [v+u*(1+self.rate*(g-self.fee)) for u,v,g in zip(old,self.active,action)]
        self.counts['background_frames_replayed'] += 1

    def settle(self, gains):
        self.paid += 1
        self.pending.append(tuple(gains))
        if self.time >= 3:
            self.frames.append(tuple(self.pending))
        self.pending.clear()
        if self.time >= 3 and self.time % 2:
            stop = (self.paid*len(self.groups)+self.length-1)//self.length
            while self.group_cursor < stop:
                self.build_group(self.group_cursor)
                self.group_cursor += 1
                self.counts['background_groups_prepared'] += 1
        elif self.time >= 4:
            # The current frame is available before the second replay slot.
            for _ in range(min(2,len(self.frames))):
                self.replay(self.frames.popleft())
            assert len(self.frames) == self.length-self.paid

    def finish(self, returned, exact, low, cuts, reference):
        assert self.paid == self.length and not self.pending
        self.frozen[self.time] = Record(tuple(exact), tuple(low),
            tuple(tuple(c.copy() for c in group) for group in cuts), tuple(reference))
        if self.time >= 4 and self.time % 2 == 0:
            assert not self.frames and not self.parked
            assert self.active == [a*b*d for a,b,d in zip(self.snapshot,
                self.frozen[self.time-1].exact, self.frozen[self.time].exact)]
            assert all(a <= b <= d for a,b,d in zip(reference,self.active,returned))
            self.counts['switched_at_root_boundary'] += 1
            self.counts['strict_switch_debits'] += sum(a<b for a,b in zip(self.active,returned))
            for t in (self.time-3,self.time-2):
                del self.frozen[t]
            return self.active
        return returned


def check():
    out = {}
    for sign, floating, length in ((-1,False,8), (1,True,9)):
        data = run(sign, root_fan=length, float_accounts=floating, lagged=True)
        assert data['switched_at_root_boundary'] == 3
        assert data['background_frames_replayed'] == 42
        assert data['strict_switch_debits'] > 0
        out[f'{sign}/{floating}/{length}'] = data
    # Inject a restart at the next calibration request, before it can produce
    # a feedback, a completed frame, or an extra unit of background work.
    for stop, prepared, replayed in ((0,0,0), (17,24,0), (25,56,8)):
        data = run(-1, lagged=True, abort_after=stop)
        assert data.get('physical_quotes',0) == stop and data['injected_interrupted_request'] == 1
        assert data.get('background_groups_prepared',0) == prepared
        assert data.get('background_frames_replayed',0) == replayed
        out[f'interrupt/{stop}'] = data
    return out


if __name__ == '__main__':
    for name, result in check().items():
        print(name, result)
