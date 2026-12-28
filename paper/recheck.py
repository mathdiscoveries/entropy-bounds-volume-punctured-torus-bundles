"""A second, separate check of the finite table.

This program was written from the definitions in the paper and shares no code
with certificate.py.  If the arguments of a term F are the sides of a
triangle, it computes F at the angles of the triangle, where the maximum is
attained, instead of an upper bound at rounded angles.  Otherwise F is pi
times the logarithm of the largest argument.  It works in decimal arithmetic
with 50 digits and with other series.  It does not bound its rounding errors,
so it confirms the result of certificate.py and does not replace that program
in the proof.
"""
# Standard Library
import itertools
import json
from decimal import Decimal as D
from decimal import getcontext
from pathlib import Path

getcontext().prec = 50
TERMS = 45  # of the series in lam: they fall like 16^-n


def zeta_table(top):
    """zeta(2), zeta(4), ..., zeta(2 top) by Borwein's alternating sum."""
    n, partial, total, term = 80, [], 0, 1  # term = (n+i-1)! 4^i n/(n-i)!(2i)!
    for i in range(n + 1):
        total += term
        partial.append(total)
        term = term * 4 * (n + i) * (n - i) // ((2 * i + 1) * (2 * i + 2))
    out = []
    for s in range(2, 2 * top + 1, 2):
        acc = sum((-1)**k * D(partial[k] - total) / D(k + 1)**s
                  for k in range(n))
        out.append(-acc / (total * (1 - D(2)**(1 - s))))
    return out


def atan(x):
    """Arc tangent for x >= 0, after halving the angle five times."""
    for _ in range(5):
        x = x / (1 + (1 + x * x).sqrt())
    power, acc, n = x, D(0), 0
    while abs(power) > D(10)**-55:
        acc += power / (2 * n + 1)
        power, n = -power * x * x, n + 1
    return 32 * acc


PI = 4 * atan(D(1))
COEF = [(z - 1) / (n * (2 * n + 1))
        for n, z in enumerate(zeta_table(TERMS), 1)]


def lam(x):
    """Lobachevsky function for 0 < x < pi.

    With z = x/pi <= 1/2 the first factor of the sine product is kept apart:
    log(2 sin pi z) = log(2 pi z) + log(1 - z^2)
                      - sum (zeta(2n) - 1) z^(2n) / n.
    """
    if 2 * x > PI:
        return -lam(PI - x)
    z = x / PI
    acc, power = D(0), z
    for c in COEF:
        power *= z * z
        acc += c * power
    return PI * (3 * z - z * (2 * x).ln() - z * (1 - z * z).ln() -
                 ((1 + z) / (1 - z)).ln() + acc)


MEMO = {}


def big_f(*sides):
    """The maximum F(A1, A2, A3) itself."""
    key = tuple(sorted(sides))
    if key not in MEMO:
        a, b, c = key
        if c >= a + b:
            MEMO[key] = PI * c.ln()
        else:
            # tan^2 of half the angle opposite to x
            angles = [
                2 * atan(((x - y + w) * (x + y - w) /
                          ((x + y + w) * (y + w - x))).sqrt())
                for x, y, w in ((a, b, c), (b, a, c), (c, a, b))
            ]
            if abs(sum(angles) - PI) > D(10)**-40:
                raise ValueError(f'angles of {key}')
            MEMO[key] = sum(lam(t) + t * s.ln() for t, s in zip(angles, key))
    return MEMO[key]


def value(s, piv, fan):
    """The summand V(s) of the current syllable, of class s[2]."""
    p, before, after = piv[s[1:4]], piv[s[0:3]], piv[s[2:5]]
    q, following = fan[s[1:4]], fan[s[2:5]]
    if s[2] == 6:
        body = (big_f(p * p, q[0]**2, before * (q[0] + p)) +
                big_f(p * p, q[1]**2, after * (q[1] + p)))
    else:
        row = [before, *q, after]
        body = sum(
            big_f(p * p, row[j]**2, row[j - 1] * row[j + 1])
            for j in range(1, s[2]))
    last = q[-1] if q else before
    first = following[0] if following else piv[s[3:6]]
    return (body + big_f(p * p, after * after, last * first) - 2 * PI *
            (p.ln() + sum(x.ln() for x in q)))


GOLD = (1 + D(5).sqrt()) / 2


def entropy(s):
    """e(s), the logarithm of the smaller end value of m."""
    low, high = D(1), None  # None stands for infinity
    for b in map(D, (s[5], s[4], s[3])):
        low, high = (b + (0 if high is None else 1 / high),
                     None if b == 6 else b + 1 / low)
    u = s[1] + 1 / (s[0] + 1 / GOLD)
    v = s[2] + 1 / (s[1] + 1 / GOLD)
    lead = u * s[2] + 1
    ends = [lead / v if t is None else (lead * t + u) / (v * t + 1)
            for t in (low, high)]
    return min(ends).ln()


def main():
    raw = (Path(__file__).parent / 'certificate_table.json').read_text()
    table = json.loads(raw)
    unit, scale = D(table['wden']), D(table['pden'])
    piv, fan, long_ok = {}, {}, 0
    for name, row in table['weights'].items():
        key = tuple(map(int, name.split(',')))
        piv[key] = D(row['P']) / unit
        fan[key] = [x / unit for x in row['L'] + row['R']]
        if len(fan[key]) != (2 if key[1] == 6 else key[1] - 1):
            raise ValueError(f'number of weights of {key}')
        if min([piv[key], *fan[key]]) <= 0:
            raise ValueError(f'sign of a weight of {key}')
        if key[1] == 6:
            long_ok += abs(fan[key][0] - fan[key][1]) <= 2 * piv[key]
    if len(piv) != 216 or long_ok != 36 or piv[1, 1, 1] != 1:
        raise ValueError('shape of the table')
    phi = {tuple(map(int, k.split(','))): v / scale
           for k, v in table['phi'].items()}
    c0 = 3 * lam(PI / 3) / GOLD.ln()
    ones, bounds = (1, ) * 6, {}
    for s in itertools.product(range(1, 7), repeat=6):
        bounds[s] = value(s, piv, fan) - c0 * entropy(s) + (phi[s[:5]] -
                                                            phi[s[1:]])
    if abs(bounds.pop(ones)) > D(10)**-40:
        raise ValueError('the window of ones is not zero')
    worst = max(bounds, key=bounds.get)
    if len(bounds) != 6**6 - 1 or 200 * bounds[worst] > -1:
        raise ValueError(f'{len(bounds)} windows, worst {worst}')
    print(f'c0 = {c0:.20f}')
    print(f'{len(bounds)} windows, largest value {bounds[worst]:.12f} at '
          f'{",".join(map(str, worst))}')
    print('SECOND CHECK PASSED')


if __name__ == '__main__':
    main()
