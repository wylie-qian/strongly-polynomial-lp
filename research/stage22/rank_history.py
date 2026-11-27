"""Persistent ordered counts of thresholds observed on an actual quote stream."""

from __future__ import annotations

from dataclasses import dataclass
from random import Random


@dataclass(frozen=True, slots=True)
class Node:
    key: int
    count: int
    left: Node | None
    right: Node | None
    height: int
    total: int


def height(node):
    return node.height if node else 0


def total(node):
    return node.total if node else 0


def node(key, count, left=None, right=None):
    return Node(key, count, left, right, 1+max(height(left), height(right)),
                count+total(left)+total(right))


def rotate_left(top):
    right = top.right
    return node(right.key, right.count, node(top.key, top.count, top.left, right.left), right.right)


def rotate_right(top):
    left = top.left
    return node(left.key, left.count, left.left, node(top.key, top.count, left.right, top.right))


def add(tree, key, count=1):
    assert count > 0
    if tree is None:
        return node(key, count)
    if tree.key == key:
        return node(key, tree.count+count, tree.left, tree.right)
    if key < tree.key:
        top = node(tree.key, tree.count, add(tree.left, key, count), tree.right)
        if height(top.left)-height(top.right) > 1:
            if key > top.left.key:
                top = node(top.key, top.count, rotate_left(top.left), top.right)
            return rotate_right(top)
    else:
        top = node(tree.key, tree.count, tree.left, add(tree.right, key, count))
        if height(top.right)-height(top.left) > 1:
            if key < top.right.key:
                top = node(top.key, top.count, top.left, rotate_right(top.right))
            return rotate_left(top)
    return top


def rank(tree, key):
    count = 0
    while tree:
        if key < tree.key:
            tree = tree.left
        else:
            count += total(tree.left)+tree.count
            tree = tree.right
    return count


def select_since(before, after, position):
    """Smallest key whose cumulative increment is at least position."""
    assert 1 <= position <= total(after)-total(before)
    prefix, result = 0, None
    while after:
        through = prefix+total(after.left)+after.count
        if through-rank(before, after.key) >= position:
            result = after.key
            after = after.left
        else:
            prefix = through
            after = after.right
    return result


def retained(before, after, budget):
    step = budget+1
    cuts = []
    for position in range(step, total(after)-total(before)+1, step):
        key = select_since(before, after, position)
        if not cuts or key != cuts[-1]:
            cuts.append(key)
    return cuts


def check():
    rng = Random(7311)
    samples = [[i//3-9 for i in range(65)], [7]*43+[-10**90, 10**88, -1, 0]*5,
               [rng.randrange(-33, 34) for _ in range(75)]]
    cases = 0
    for data in samples:
        versions = [None]
        for value in data:
            versions.append(add(versions[-1], value))
        for start in range(0, len(data)+1, 3):
            for end in range(start, len(data)+1, 4):
                sorted_slice = sorted(data[start:end])
                for budget in (0, 1, 4, 12):
                    sampled = sorted_slice[budget::budget+1]
                    expected = list(dict.fromkeys(sampled))
                    assert retained(versions[start], versions[end], budget) == expected
                    cases += 1
    return {"snapshots": sum(len(data)+1 for data in samples), "interval rank checks": cases}


if __name__ == "__main__":
    print(check())
