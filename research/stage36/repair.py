"""Original transfer failure does not imply an independent new mother minor.

This is a local interface counterexample, not a hard run of the full solver:
an exact original negative row already exits at the cold state. The diagnostic
continuation uses the actual Stage36 cold chart and capped-coverage LP.
"""

from fractions import Fraction as F
import json
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage19.certificate_histories import cached_certificate
from research.stage20.cached_minor_escape import cache_for_table
from research.stage26.basis import check_chart, pow2, scaled_basis
from research.stage31.decoder import Restart
from research.stage36.calibration_registers import ColdRegisterChart
from research.stage36.labels import (
    box_program, coverage_labels, dot, dual_rows, max_lp, paired,
    parameters, precision,
)


def coverage_coefficients(rows, opposite, n):
    """The identical actual coverage program, retaining its row coefficients."""
    tau, epsilon, _ = parameters(n)
    basis = paired(rows, opposite, n)
    a, b, columns = box_program(basis, n, epsilon, tau)
    rank = len(basis)
    point, value, pivots = max_lp(a, b, (0,)*(2*rank)+(1,)*(2*n))
    beta = tuple(point[i]-point[rank+i] for i in range(rank))
    cover = point[2*rank:]
    y = tuple(dot(column, point) for column in columns)
    labels = tuple(1 if cover[i] >= F(1, 2) else -1 for i in range(n))
    assert (labels, cover, value, pivots) == coverage_labels(rows, opposite, n)
    assert all(y[j] == sum(beta[i]*basis[i][j] for i in range(rank))
               for j in range(2*n))
    return labels, beta, cover, y, value


def check_case(height=180):
    tiny, n = pow2(-height), 3
    rows = ((F(1), -tiny, F(1)),)
    opposite = dual_rows(rows, (0,), n)
    # This actual original certificate must be checked before interpreting the
    # continuation as a production run. It resolves target zero immediately.
    cold = cached_certificate(cache_for_table(rows, opposite), 0,
                              {1: opposite, -1: rows})
    assert cold is not None and cold['side'] == -1
    assert opposite[0] == (tiny, F(1), F(0))
    assert dot(rows[0], opposite[0]) == 0 and min(opposite[0]) >= 0

    events = []
    with patch('research.stage25.calibration.precision', precision):
        chart = ColdRegisterChart(rows, (0,), test_height=max(512, 2*height))
        assert not chart.learned and not chart.decoded
        zero = (0,)*n
        try:
            chart.reply(zero)
        except Restart:
            assert chart.learned == [(1,)]
            events.append({'status': 'learn', 'price': zero,
                           'new_mother': (1,), 'raw_log2': -height})
        else:
            raise AssertionError('the cold non-small minor must cause learning')

        reports = []
        for price in (zero, zero, (0, -height, 0)):
            reply = chart.reply(price)
            scales = tuple(pow2(-p) for p in price)
            check_chart(chart, reply, scales)
            check_chart(chart, reply, chart.scales)
            short, dual = reply[:2]
            labels, beta, cover, y, value = coverage_coefficients(short, dual, n)
            original_scaled = scaled_basis(rows, scales, reply[2])
            transferred = tuple(beta[0]*a for a in original_scaled[0])
            assert chart.learned == [(1,)]
            if price == zero:
                assert short == [(F(1), F(0), F(1))]
                assert labels == (1, -1, 1) and cover[0] == cover[2] == 1
                assert beta[0] > 0 and transferred[1] < 0
                assert transferred[1] == -tiny*beta[0]
                assert chart.decoded[(1,)] == -height
            else:
                assert short == [(F(1), -F(1), F(1))]
                assert labels == (-1,)*n
                assert tuple(map(tuple, original_scaled)) == tuple(short)
            record = {'status': 'success', 'price': price, 'labels': labels,
                      'short_positive_rows': short, 'coverage_beta': beta,
                      'coverage_weights': cover, 'coverage_objective': value,
                      'positive_beta_original_transfer': transferred,
                      'learned_mothers': list(chart.learned)}
            reports.append(record)
            events.append(record)

        assert reports[0] == reports[1]
        # Rank one: these are ALL nonzero original maximum minors, not merely
        # those queried by the chosen history. Their log magnitudes are 0,-H,0.
        assert set(chart.raw) == {(0,), (1,), (2,)}
        assert {abs(v) for v in chart.raw.values()} == {F(1), tiny}
        assert all(chart.decoded[key] == (-height if key == (1,) else 0)
                   for key in chart.raw)
        assert chart.counters['restarts'] == 1
        tau, epsilon, error = parameters(n)
        return {
            'dimension': n, 'rank': 1, 'height': height,
            'original_row': rows[0],
            'cold_original_certificate': opposite[0],
            'cold_original_certificate_side': cold['side'],
            'production_paid_roots_before_exit': 0,
            'parameters': {'tau': tau, 'epsilon': epsilon, 'error': error,
                           'truncation_cutoff': chart.spec.cutoff,
                           'gap_budget': chart.spec.gap_budget},
            'events': events,
            'all_original_nonzero_maximal_minor_keys': sorted(chart.raw),
            'all_original_nonzero_maximal_minor_log2': [0, -height, 0],
            'entire_original_mother_universe_already_decoded': True,
            'new_independent_mother_available_after_transfer_failure': False,
            'same_price_failures': 2,
            'cached_log_direct_jump_succeeds': True,
            'scope': 'Actual cold diagnostic calibration after an available original row exit; refutes only transfer failure implies independent new minor. It is not a funded solver history or a root-budget lower bound.',
        }


def checks():
    return {'counterexample': check_case(),
            'parameter_family': [check_case(height) for height in (120, 240)]}


if __name__ == '__main__':
    result = checks()
    destination = Path(__file__).with_suffix('.json')
    destination.write_text(json.dumps(result, default=str, indent=2, sort_keys=True)+'\n')
    print(json.dumps(result, default=str, ensure_ascii=False, sort_keys=True))
