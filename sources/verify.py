"""Finite checks for the entropy/volume and determinant/volume theorem.

Run:  python3 verify.py      (standard library only, no network)

Reads one data file, certificate_table.json, from the folder of this
program.  Exit status 0 only if every check below passes.

Rigorous checks (integers, fractions, outward-rounded intervals):
  T1  shape of the table: weights and denominators are positive integers,
      numerators of the potential are integers of either sign or zero
  T2  |Q - R| <= 2P in the 36 contexts of a long syllable
  T3  the 46655 windows other than (1,1,1,1,1,1): cost + phi - phi' <= -1/200
  T4  the window (1,1,1,1,1,1), whose cost is exactly 0: bound >= 0 and tiny
  T5  the constants c0 and 2 c0 < 2 pi
  T6  reduced Burau matrices at t = -1: braid relations, the full twist
      on 3 strands is -I, the 5-strand braid b is in the kernel
  T7  determinant formula for 525 braids: 105 cyclic syllable sequences of
      exponent sum <= 10 (up to rotation and reversal), m = -2, ..., 2
  T8  the action of P = (s2 s3)^6 on the free generators; for a list of six
      faces that is typed in: every arc of c and of d lies on two faces,
      every face has one closed boundary curve, and Euler's formula holds
      (proof.md, Section 14, derives the curves and the faces)
  T9  the matrix [[65,-8],[-8,1]] of Thurston's construction
Floating-point evidence (not used in the proof):
  E1  volumes of the bundles of the same 105 sequences against (A)
  E2  lengths of b^2(x1) and b^3(x1) in the free group: their ratio against
      the dilatation 65.98... of b

If one argument of an F-term is at least the sum of the other two, the term
is pi times the logarithm of that argument.  This happens for 36 triples.
Every other F-term is bounded above by the tangent inequality at a rational
point (z1, z2, z3) of the angle simplex, in units of pi, so no angle has
to be enclosed.  Floats only choose that point.
"""
# Standard Library
import hashlib
import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

SHA = '7181b1a33fee14ac97dd15ddff1342b12de83764b6301983481975d3525a1403'
B = 64  # fixed-point bits
U = 1 << B
NT = 30  # zeta terms


# ---------------------------------------------------------------- intervals
def dn(a, b):
    return a // b


def up(a, b):
    return -((-a) // b)


def rat(q):
    if type(q) is float:
        raise TypeError('inexact value: %r' % (q, ))
    q = Fraction(q)
    return (dn(q.numerator * U, q.denominator),
            up(q.numerator * U, q.denominator))


def add(*xs):
    return sum(x[0] for x in xs), sum(x[1] for x in xs)


def neg(x):
    return -x[1], -x[0]


def mul(x, y):
    p = [a * b for a in x for b in y]
    return dn(min(p), U), up(max(p), U)


def quo(x, y):
    if y[0] <= 0:
        raise ValueError('divisor not positive: %r' % (y, ))
    p = [(a * U, b) for a in x for b in y]
    return min(dn(*t) for t in p), max(up(*t) for t in p)


def times(x, q):
    """Interval times an exact fraction."""
    if type(q) not in (int, Fraction):
        raise TypeError('inexact factor: %r' % (q, ))
    q = Fraction(q)
    p = [a * q.numerator for a in x]
    return dn(min(p), q.denominator), up(max(p), q.denominator)


def atanh_inv(k):
    """atanh(1/k), k >= 3 an integer: tail below twice the next term."""
    lo = hi = 0
    n, pw = 0, k
    while pw * (2 * n + 1) < 4 * U:
        lo += dn(U, pw * (2 * n + 1))
        hi += up(U, pw * (2 * n + 1))
        n, pw = n + 1, pw * k * k
    return lo, hi + 2


def atan_inv(k):
    """atan(1/k), alternating series, error below the first omitted term."""
    lo = hi = 0
    n, pw = 0, k
    while pw * (2 * n + 1) < 4 * U:
        a, b = dn(U, pw * (2 * n + 1)), up(U, pw * (2 * n + 1))
        lo, hi = (lo + a, hi + b) if n % 2 == 0 else (lo - b, hi - a)
        n, pw = n + 1, pw * k * k
    return lo - 1, hi + 1


LN2 = times(atanh_inv(3), 2)
PI = add(times(atan_inv(5), 16), neg(times(atan_inv(239), 4)))
LOGS = {}


def ln_ratio(p, q):
    """log(p/q) for integers p, q > 0."""
    if (p, q) in LOGS:
        return LOGS[p, q]
    if p <= 0 or q <= 0:
        raise ValueError('log of a non-positive number')
    k = p.bit_length() - q.bit_length()
    a, b = (p, q << k) if k >= 0 else (p << -k, q)  # a/b in (1/2, 2)
    if 3 * a > 4 * b:
        k, b = k + 1, 2 * b
    elif 3 * a < 2 * b:
        k, a = k - 1, 2 * a
    # now 2/3 <= a/b <= 4/3, so |w| <= 1/5
    num, den = a - b, a + b
    zl, zh = dn(num * U, den), up(num * U, den)
    m = max(abs(zl), abs(zh))
    # sum w^(2n+1)/(2n+1) on the exact w, by enclosing |w|
    s = 1 if num >= 0 else -1
    al, ah = dn(abs(num) * U, den), m
    wl, wh = dn(al * al, U), up(ah * ah, U)
    lo = hi = 0
    n, tl, th = 0, al, ah
    while th > 1:
        lo += dn(tl, 2 * n + 1)
        hi += up(th, 2 * n + 1)
        n, tl, th = n + 1, dn(tl * wl, U), up(th * wh, U)
    hi += 2  # remainder <= th / (1 - 1/25)
    at = (lo, hi) if s > 0 else (-hi, -lo)
    out = add(times(LN2, k), times(at, 2))
    if q < 1 << 62:
        LOGS[p, q] = out
    return out


def ln(x):
    return ln_ratio(x[0], U)[0], ln_ratio(x[1], U)[1]


def zetas(n):
    """Enclosures of zeta(2), ..., zeta(2n) from Bernoulli numbers."""
    ber = [Fraction(1)]
    for m in range(1, 2 * n + 1):
        c, acc = 1, Fraction(0)
        for k in range(m):
            acc += c * ber[k]
            c = c * (m + 1 - k) // (k + 1)
        ber.append(-acc / (m + 1))
    out, fact, pw = [], 1, (U, U)
    tp2 = mul(times(PI, 2), times(PI, 2))
    for k in range(1, n + 1):
        fact *= (2 * k - 1) * 2 * k
        pw = mul(pw, tp2)
        # |B_2k| / (2 (2k)!) is tiny: scale before rounding
        c = abs(ber[2 * k]) / (2 * fact)
        out.append((dn(pw[0] * c.numerator, c.denominator),
                    up(pw[1] * c.numerator, c.denominator)))
    return out


ZETA = zetas(NT)
LNPI = ln(PI)


def lob_and_logsin(z):
    """(Lob(pi z)/pi, log(2 sin(pi z))) for a rational z in (0, 1).

    For 0 < z <= 1/2, from sin x = x prod (1 - x^2/(pi n)^2):
      log(2 sin pi z) = log(2 pi z) - sum zeta(2n) z^2n / n,
      Lob(pi z)/pi = z - z log(2 pi z) + sum zeta(2n) z^(2n+1)/(n(2n+1)).
    The terms after n = NT add up to less than 2 z^(2NT+2) / (1 - z^2)
    <= (8/3) 4^-(NT+1).  For z > 1/2 use Lob(pi - x) = -Lob(x).
    """
    if not 0 < z < 1:
        raise ValueError('angle out of range: %s' % z)
    if 2 * z > 1:
        a, b = lob_and_logsin(1 - z)
        return neg(a), b
    lg = add(ln_ratio(2 * z.numerator, z.denominator), LNPI)
    zi = rat(z)
    w = mul(zi, zi)
    pw = (U, U)
    s1, s2 = [0, 0], [0, 0]
    for n in range(1, NT + 1):
        pw = dn(pw[0] * w[0], U), up(pw[1] * w[1], U)
        tl, th = dn(ZETA[n - 1][0] * pw[0], U), up(ZETA[n - 1][1] * pw[1], U)
        s1[0] += dn(tl, n)
        s1[1] += up(th, n)
        s2[0] += dn(tl, n * (2 * n + 1))
        s2[1] += up(th, n * (2 * n + 1))
    tail = rat(Fraction(8, 3) / 4**(NT + 1))[1]
    s1[1] += tail
    s2[1] += tail
    lob = add(zi, neg(times(lg, z)), times(tuple(s2), z))
    return lob, add(lg, neg(tuple(s1)))


# ------------------------------------------------------------- the F-terms
class Terms:
    """Upper bounds of F at rational arguments n / den."""

    def __init__(self, den):
        self.lden = ln_ratio(den, 1)
        self.memo = {}
        self.flat = 0

    def angles(self, sides):
        """Dyadic z_k near angle_k/pi, positive, with sum exactly 1."""
        m = max(sides)
        x, y, w = (s / m for s in sides)
        out = []
        for a, b, c in ((x, y, w), (y, w, x)):
            t = (a - b + c) * (a + b - c) / ((a + b + c) * (b + c - a))
            th = 2 * math.atan(math.sqrt(t)) / math.pi
            out.append(Fraction(round(th * 2**56), 2**56))
        return out + [1 - out[0] - out[1]]

    def upper(self, *sides):
        """Integer h with F(sides/den) <= h / U."""
        key = tuple(sorted(sides))
        if key in self.memo:
            return self.memo[key]
        logs = [add(ln_ratio(s, 1), neg(self.lden)) for s in key]
        if key[2] >= key[0] + key[1]:
            self.flat += 1
            out = mul(PI, logs[2])[1]
        else:
            total, worst = (0, 0), None
            for z, lg in zip(self.angles(key), logs):
                lob, ls = lob_and_logsin(z)
                total = add(total, lob, times(ls, z))
                d = add(lg, neg(ls))[1]
                worst = d if worst is None else max(worst, d)
            out = mul(PI, (total[1] + worst, total[1] + worst))[1]
        self.memo[key] = out
        return out


# ------------------------------------------------------------- certificate
def pairs_once(pairs):
    out = dict(pairs)
    if len(out) != len(pairs):
        raise ValueError('repeated key in the table')
    return out


def load():
    raw = (Path(__file__).parent / 'certificate_table.json').read_bytes()
    print('table: %d bytes, sha256 %s' %
          (len(raw), hashlib.sha256(raw).hexdigest()))
    tab = json.loads(raw, object_pairs_hook=pairs_once)
    return hashlib.sha256(raw).hexdigest() == SHA, tab


def good(n):
    return type(n) is int and n > 0


def check_shape(tab):
    S = range(1, 7)
    if tab['a0'] != 6 or tab['delta'] != [5, 1000]:
        return False
    if not good(tab['wden']) or not good(tab['pden']):
        return False
    W, phi = tab['weights'], tab['phi']
    if set(W) != {'%d,%d,%d' % t for t in itertools.product(S, repeat=3)}:
        return False
    if set(phi) != {
            '%d,%d,%d,%d,%d' % t for t in itertools.product(S, repeat=5)
    }:
        return False
    for key, w in W.items():
        y = int(key.split(',')[1])
        if (len(w['L']), len(w['R'])) != ((y - 1, 0) if y < 6 else (1, 1)):
            return False
        if not all(map(good, [w['P']] + w['L'] + w['R'])):
            return False
    if not all(type(v) is int for v in phi.values()):
        return False
    return W['1,1,1'] == {'P': tab['wden'], 'L': [], 'R': []}


class Certificate:

    def __init__(self, tab):
        self.den = tab['wden']
        self.pden = tab['pden']
        ints = lambda s: tuple(map(int, s.split(',')))
        self.W = {ints(k): v for k, v in tab['weights'].items()}
        self.phi = {ints(k): v for k, v in tab['phi'].items()}
        self.F = Terms(self.den**2)
        self.lden = ln_ratio(self.den, 1)
        r = math.isqrt(5 * U * U)
        self.g = ((r + U) // 2, (r + U) // 2 + 1)
        # Lob(pi/3)/pi: the formula of lob_and_logsin at z = 1/3
        third = lob_and_logsin(Fraction(1, 3))[0]
        self.v = times(mul(PI, third), 3)
        self.c0 = quo(self.v, ln(self.g))
        self.fans, self.heads, self.tails = {}, {}, {}

    def fan(self, s):
        """(upper bound of T - E, last weight) from s0..s4."""
        if s in self.fans:
            return self.fans[s]
        left, me, right = self.W[s[:3]], self.W[s[1:4]], self.W[s[2:5]]
        p, F = me['P'], self.F.upper
        ws = [p] + me['L'] + me['R']
        edge = add(*[add(ln_ratio(x, 1), neg(self.lden)) for x in ws])
        if s[2] < 6:
            q = [left['P']] + me['L'] + [right['P']]
            top = sum(
                F(p * p, q[j]**2, q[j - 1] * q[j + 1])
                for j in range(1, s[2]))
            last = q[-2]
        else:
            x, y = me['L'][0], me['R'][0]
            top = (F(p * p, x * x, left['P'] * (x + p)) +
                   F(p * p, y * y, right['P'] * (y + p)))
            last = y
        self.fans[s] = top - 2 * mul(PI, edge)[0], last
        return self.fans[s]

    def slope(self, x, y):
        """y + 1/(x + 1/g)."""
        inner = add(rat(x), quo((U, U), self.g))
        return add(rat(y), quo((U, U), inner))

    def entropy(self, s):
        """Lower bound of the entropy term e(s)."""
        if s[3:] not in self.tails:
            lo, hi = Fraction(1), None
            for b in map(Fraction, (s[5], s[4], s[3])):
                lo, hi = (b + (1 / hi if hi is not None else 0),
                          b + 1 / lo if b < 6 else None)
            if type(lo) is not Fraction or type(hi) not in (Fraction,
                                                            type(None)):
                raise TypeError('interval ends must be exact')
            self.tails[s[3:]] = lo, hi
        if s[:3] not in self.heads:
            p, n = self.slope(s[0], s[1]), self.slope(s[1], s[2])
            self.heads[s[:3]] = p, n, add(times(p, s[2]), (U, U))
        p, n, lead = self.heads[s[:3]]
        low = None
        for t in self.tails[s[3:]]:
            if t is None:
                m = dn(lead[0] * U, n[1])
            else:  # (lead t + p) / (n t + 1) with t = c/d, all positive
                c, d = t.numerator, t.denominator
                m = dn((lead[0] * c + p[0] * d) * U, n[1] * c + U * d)
            low = m if low is None else min(low, m)
        return ln_ratio(low, U)[0]

    def cost(self, s):
        """Upper bound of V(s) - c0 e(s)."""
        body, last = self.fan(s[:5])
        p, r = self.W[s[1:4]]['P'], self.W[s[2:5]]
        first = self.W[s[3:6]]['P'] if s[3] == 1 else r['L'][0]
        hinge = self.F.upper(p * p, r['P']**2, last * first)
        e = self.entropy(s)
        return body + hinge - mul(self.c0, (e, e))[0]

    def long_syllables(self):
        keys = [k for k in self.W if k[1] == 6]
        ok = all(
            abs(self.W[k]['L'][0] - self.W[k]['R'][0]) <= 2 * self.W[k]['P']
            for k in keys)
        return ok and len(keys) == 36

    def windows(self):
        count, worst = 0, None
        for s in itertools.product(range(1, 7), repeat=6):
            if s == (1, ) * 6:
                continue
            count += 1
            dphi = up((self.phi[s[:5]] - self.phi[s[1:]]) * U, self.pden)
            val = self.cost(s) + dphi
            if worst is None or val > worst[0]:
                worst = val, s
        return count, worst


# ----------------------------------------------------------- braid matrices
def mm(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def burau(n, i):
    """Reduced Burau matrix of s_|i| (or its inverse) at t = -1."""
    m, k = eye(n - 1), abs(i) - 1
    s = 1 if i > 0 else -1
    if k > 0:
        m[k][k - 1] = -s
    if k < n - 2:
        m[k][k + 1] = s
    return m


def image(n, word):
    m = eye(n - 1)
    for i in word:
        m = mm(m, burau(n, i))
    return m


def det(m):
    m = [[Fraction(x) for x in r] for r in m]
    out = Fraction(1)
    for i in range(len(m)):
        p = next((r for r in range(i, len(m)) if m[r][i]), None)
        if p is None:
            return 0
        if p != i:
            m[i], m[p], out = m[p], m[i], -out
        out *= m[i][i]
        for r in range(i + 1, len(m)):
            f = m[r][i] / m[i][i]
            m[r] = [x - f * y for x, y in zip(m[r], m[i])]
    return int(out)


def link_det(n, word):
    m = image(n, word)
    e = eye(n - 1)
    return abs(det([[a - b for a, b in zip(r, q)] for r, q in zip(e, m)]))


PW = [2, 3] * 6
BW = PW + [1, 4] + [-x for x in reversed(PW)] + [-4, -1]


def check_burau():
    ok = True
    for n in (3, 5):
        for i in range(1, n):
            ok &= image(n, [i, -i]) == eye(n - 1)
            for j in range(1, n):
                if abs(i - j) == 1:
                    ok &= image(n, [i, j, i]) == image(n, [j, i, j])
                elif i != j:
                    ok &= image(n, [i, j]) == image(n, [j, i])
    ok &= image(3, [1, 2] * 3) == [[-1, 0], [0, -1]]
    ok &= image(3, [1]) == [[1, 1], [0, 1]]
    ok &= image(3, [-2]) == [[1, 0], [1, 1]]
    ok &= image(5, PW) == eye(4) and image(5, BW) == eye(4)
    ok &= len(BW) == 28 and sum(1 if x > 0 else -1 for x in BW) == 0
    ok &= all(link_det(5, BW * m) == 0 for m in (1, 2, 3))
    # known determinants: trefoil, figure-eight knot, Borromean rings, unknot,
    # torus knot T(2,5)
    ok &= link_det(3, [1, 1, 1, 2]) == 3
    ok &= link_det(3, [1, -2] * 2) == 5 and link_det(3, [1, -2] * 3) == 16
    ok &= link_det(5, [1, 2, 3, 4]) == 1
    ok &= link_det(5, [1] * 5 + [2, 3, 4]) == 5
    return ok


def necklaces(top):
    """Cyclic syllable sequences of even length with sum <= top, up to
    rotation and reversal."""
    seen = set()

    def grow(pre, left):
        if pre and len(pre) % 2 == 0:
            n = len(pre)
            forms = [
                t[i:] + t[:i] for t in (pre, pre[::-1]) for i in range(n)
            ]
            seen.add(min(forms))
        for a in range(1, left + 1):
            grow(pre + (a, ), left - a)

    grow((), top)
    return sorted(seen, key=lambda t: (sum(t), len(t), t))


def trace_of(word):
    a, b, c, d = 1, 0, 0, 1
    for k, x in enumerate(word):
        if k % 2 == 0:  # L^x
            a, c = a + x * b, c + x * d
        else:  # R^x
            b, d = b + x * a, d + x * c
    return a + d


def check_determinants(words):
    n = 0
    for w in words:
        tr = trace_of(w)
        core = []
        for k, a in enumerate(w):
            core += [1] * a if k % 2 == 0 else [-2] * a
        for m in range(-2, 3):
            full = [1, 2] * (3 * m) if m >= 0 else [-2, -1] * (-3 * m)
            want = tr - 2 if m % 2 == 0 else tr + 2
            if link_det(3, full + core) != want:
                return n, False
            n += 1
    return n, True


# ---------------------------------------------- the curves for five strands
def free(w):
    out = []
    for x in w:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def act(word, w):
    """Artin action: s_i sends x_i to x_i x_{i+1} x_i^-1, x_{i+1} to x_i."""
    for i in word:
        k = abs(i)
        if i > 0:
            im = {k: (k, k + 1, -k), k + 1: (k, )}
        else:
            im = {k: (k + 1, ), k + 1: (-(k + 1), k, k + 1)}
        res = []
        for x in w:
            y = im.get(abs(x), (abs(x), ))
            res += y if x > 0 else [-t for t in reversed(y)]
        w = free(res)
    return w


def closed(arcs):
    """True if the arcs, given by their ends, form one closed curve."""
    left = list(arcs)
    start, here = left.pop(0)
    while left:
        step = next((a for a in left if here in a), None)
        if step is None or here == start:
            return False
        left.remove(step)
        here = step[1] if step[0] == here else step[0]
    return here == start


def check_curves():
    """P acts on x1, ..., x5 as the square of the twist about the curve c
    round p2, p3, p4: it fixes x1 and x5 and conjugates x2, x3, x4 by
    (x2 x3 x4)^2 or its inverse.  The faces of the 4-valent graph c u d are
    typed in below.  Checked are only that every arc lies on two faces, that
    the boundary of every face is one closed curve, and Euler's formula, not
    the geometry.  Also checks the matrix product of T9."""
    c = (2, 3, 4)
    ok = act([2, 3] * 3, c) == c
    for k in (1, 5):
        ok &= act(PW, (k, )) == (k, )
    conj = {act(PW, (k, )) == free(c * 2 + (k, ) + (-4, -3, -2) * 2)
            for k in (2, 3, 4)}
    conj2 = {act(PW, (k, )) == free((-4, -3, -2) * 2 + (k, ) + c * 2)
             for k in (2, 3, 4)}
    ok &= conj == {True} or conj2 == {True}
    # faces: c is a circle; q crosses it at A (above) and B (below); d is
    # the boundary of a thin strip about q, so it meets c in A-, A+ next
    # to A and B-, B+ next to B.  Cyclic order on c: A-, A+, B+, B-, where
    # "-" is the side of p2 and "+" the side of p4.
    pts = ['A-', 'A+', 'B+', 'B-']
    cn = {frozenset(e) for e in zip(pts, pts[1:] + pts[:1])}
    dn_ = {
        'end p1': ('A-', 'A+'),
        'by p2': ('A-', 'B-'),
        'by p4': ('A+', 'B+'),
        'end p5': ('B-', 'B+')
    }
    faces = {
        'p1': ([('A-', 'A+')], ['end p1']),
        'p5': ([('B-', 'B+')], ['end p5']),
        'p3': ([('A-', 'A+'), ('B-', 'B+')], ['by p2', 'by p4']),
        'p2': ([('A-', 'B-')], ['by p2']),
        'p4': ([('A+', 'B+')], ['by p4']),
        'inf': ([('A-', 'B-'), ('A+', 'B+')], ['end p1', 'end p5'])
    }
    use = {}
    for arcs, _ in faces.values():
        for a in arcs:
            ok &= frozenset(a) in cn
            use[frozenset(a)] = use.get(frozenset(a), 0) + 1
    ok &= all(use[e] == 2 for e in cn)
    used = [a for f in faces.values() for a in f[1]]
    ok &= sorted(used) == sorted(2 * list(dn_))
    ok &= all(closed(arcs + [dn_[a] for a in ds])
              for arcs, ds in faces.values())
    ok &= len(pts) - (len(cn) + len(dn_)) + len(faces) == 2
    a, b = [[1, -8], [0, 1]], [[1, 0], [-8, 1]]
    return ok, mm(a, b) == [[65, -8], [-8, 1]]


# ------------------------------------------- floating evidence for (A), E1
def lob_float(x):
    s, k = 0.0, 1
    z = x / math.pi
    if z > .5:
        return -lob_float(math.pi - x)
    if z <= 0:
        return 0.0
    s = z - z * math.log(2 * math.pi * z)
    for n in range(1, 30):
        ze = (ZETA[n - 1][0] / U)
        s += ze * z**(2 * n + 1) / (n * (2 * n + 1))
    return math.pi * s


def solve(m, r):
    n = len(r)
    m = [row[:] + [x] for row, x in zip(m, r)]
    for i in range(n):
        p = max(range(i, n), key=lambda t: abs(m[t][i]))
        m[i], m[p] = m[p], m[i]
        for t in range(i + 1, n):
            f = m[t][i] / m[i][i]
            if f:
                m[t] = [x - f * y for x, y in zip(m[t], m[i])]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (m[i][n] - sum(m[i][j] * x[j]
                              for j in range(i + 1, n))) / m[i][i]
    return x


def bundle_volume(word):
    """Volume of the bundle as the minimum of the dual function D(l),
    by a damped Newton method in the logarithms of the edge weights."""
    n = len(word)
    idx, k = {}, 0
    for i, a in enumerate(word):
        for j in range(a):  # j = 0 is the pivot p_i
            idx[i, j] = k
            k += 1

    def e(i, j):
        i %= n
        if j == 0:
            return idx[(i - 1) % n, 0]
        return idx[(i + 1) % n, 0] if j == word[i] else idx[i, j]

    tets = []
    for i, a in enumerate(word):
        p, nxt = idx[i, 0], idx[(i + 1) % n, 0]
        for j in range(1, a):
            tets.append(((p, p), (e(i, j), ) * 2, (e(i, j - 1), e(i, j + 1))))
        tets.append(((p, p), (nxt, nxt), (e(i, a - 1), e(i + 1, 1))))

    def value(x):
        tot = -2 * math.pi * sum(x)
        grad = [-2 * math.pi] * k
        hess = [[0.0] * k for _ in range(k)]
        for t in tets:
            ls = [x[u] + x[v] for u, v in t]
            top = max(ls)
            s = [math.exp(y - top) for y in ls]
            big = max(range(3), key=lambda q: s[q])
            if 2 * s[big] >= sum(s):
                ang = [math.pi if q == big else 0.0 for q in range(3)]
                cot = None
            else:
                ang = []
                for q in range(3):
                    a, b, c = s[q], s[q - 1], s[q - 2]
                    w = (a - b + c) * (a + b - c) / ((a + b + c) *
                                                     (b + c - a))
                    ang.append(2 * math.atan(math.sqrt(w)))
                cot = [1 / math.tan(y) for y in ang]
            tot += sum(lob_float(y) for y in ang) + sum(
                y * z for y, z in zip(ang, ls))
            for q in range(3):
                for u in t[q]:
                    grad[u] += ang[q]
            if cot:  # d angle_q / d log side_r
                for q in range(3):
                    for r in range(3):
                        c = (cot[(q + 1) % 3] + cot[(q + 2) % 3]
                             if q == r else -cot[3 - q - r])
                        for u in t[q]:
                            for v in t[r]:
                                hess[u][v] += c
        return tot, grad, hess

    x = [0.0] * k
    val, grad, hess = value(x)
    for _ in range(200):
        size = max(map(abs, grad))
        if size < 1e-10:
            break
        reg = min(1e-2, size)
        step = solve([[h + (reg if a == b else 0) + 1e-9
                       for b, h in enumerate(row)]
                      for a, row in enumerate(hess)], [-y for y in grad])
        t = 1.0
        slope = sum(a * b for a, b in zip(step, grad))
        while t > 1e-12:
            y = [a + t * b for a, b in zip(x, step)]
            new = value(y)
            if new[0] <= val + 1e-4 * t * slope + 1e-14:
                break
            t /= 2
        x, (val, grad, hess) = y, new
    return val, max(map(abs, grad))


def growth():
    """Ratio of the lengths of b^3(x) and b^2(x) in the free group; it
    tends to the dilatation, the root > 1 of t + 1/t = 66."""
    w, size = (1, ), []
    for _ in range(3):
        w = act(BW, w)
        size.append(len(w))
    return size[2] / size[1], 33 + math.sqrt(33 * 33 - 1)


def evidence(words):
    c0, least, zero, worst = 3 * lob_float(math.pi / 3) / math.log(
        (1 + 5**.5) / 2), 9e9, [], 0.0
    for w in words:
        vol, err = bundle_volume(w)
        worst = max(worst, err)
        tr = trace_of(w)
        gap = c0 * math.log((tr + math.sqrt(tr * tr - 4)) / 2) - vol
        if set(w) == {1}:
            zero.append(abs(gap))
        else:
            least = min(least, gap)
    return least, max(zero), worst


# -------------------------------------------------------------------- main
def main():
    t0 = time.time()
    res = []

    def report(name, ok, text):
        res.append(bool(ok))
        print('%-4s %s  %s  [%.1f s]' %
              (name, 'pass' if ok else 'FAIL', text, time.time() - t0),
              flush=True)

    same, tab = load()
    report('T1', same and check_shape(tab), 'table shape, 216 + 7776 keys')
    if not res[0]:
        return 1
    cert = Certificate(tab)
    report('T2', cert.long_syllables(), '36 long-syllable contexts')
    count, (val, s) = cert.windows()
    ok = count == 46655 and 200 * val <= -U
    report('T3', ok, '%d windows, largest bound %.9f at %s, %d F-terms '
           '(%d flat)' % (count, val / U, s, len(cert.F.memo), cert.F.flat))
    one = cert.cost((1, ) * 6)
    report('T4', 0 <= one < U >> 45, 'window of six ones: bound %.1e' %
           (one / U))
    c0 = cert.c0
    ok = (rat(Fraction(2109136, 10**6))[1] < c0[0]
          and c0[1] < rat(Fraction(2109137, 10**6))[0] and c0[1] < PI[0])
    ok &= rat('1.01494')[1] < cert.v[0] and cert.v[1] < rat('1.01495')[0]
    report('T5', ok, 'v_tet = %.12f, c0 = %.12f, 2 c0 = %.12f < 2 pi' %
           (cert.v[0] / U, c0[0] / U, 2 * c0[0] / U))
    report('T6', check_burau(), 'Burau matrices at t = -1')
    words = necklaces(10)
    n, ok = check_determinants(words)
    report('T7', ok, '%d determinants from %d cyclic words' % (n, len(words)))
    ok, thurston = check_curves()
    report('T8', ok, 'action of P, arcs and boundaries of six faces')
    report('T9', thurston, 'trace 66 in PSL(2,R)')
    least, zero, err = evidence(words)
    # M_A for A = L R^2 is the census manifold m009
    ok = abs(bundle_volume((1, 2))[0] - 2.66674478344906) < 1e-9
    report('E1', ok and least > 0 and zero < 1e-8 and err < 1e-6,
           'evidence only: smallest gap %.6f off powers of LR, %.1e on '
           'them, gradient %.1e' % (least, zero, err))
    got, want = growth()
    report('E2', abs(got / want - 1) < 1e-2,
           'evidence only: growth %.4f, dilatation %.4f' % (got, want))
    print('VERDICT %s' % ('PASS' if all(res) else 'FAIL'))
    return 0 if all(res) else 1


if __name__ == '__main__':
    sys.exit(main())
