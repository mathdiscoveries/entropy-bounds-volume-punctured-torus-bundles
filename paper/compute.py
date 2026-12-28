"""Constants of the paper, the finite check, and numerical tests."""

# Standard Library
import json
import math
from pathlib import Path

# First Party
import certificate as cert
from ouropen_emit import Emitter


def fixed(ends, digits, scale=1):
    """The common truncation of the two ends of an enclosure."""
    unit = 10**digits
    lo, hi = (scale * x * unit // cert.U for x in ends)
    if lo != hi:
        raise ValueError(f'{digits} digits are not determined')
    return f'{lo // unit}.{lo % unit:0{digits}d}'


def bundles(out, c0, top):
    """Floating-point volumes, one bundle for each cyclic syllable sequence
    with at most top tetrahedra, up to rotation and reversal."""
    least, worst, words = math.inf, 0.0, cert.necklaces(top)
    for word in words:
        volume, error = cert.bundle_volume(word)
        trace = cert.trace_of(word)
        entropy = math.log((trace + math.sqrt(trace * trace - 4)) / 2)
        gap = c0 * entropy - volume
        worst = max(worst, error)
        if set(word) == {1}:
            out.check(f'equality_{len(word)}', abs(gap) < 1e-9)
        else:
            least = min(least, gap)
    out.check('gradients_vanish', worst < 1e-8)
    out.check('strict_otherwise', least > 1 / 100)
    out.emit('numbundles', len(words))
    out.emit('leastgap', f'{math.floor(least * 1000) / 1000:.3f}')


def determinants(out):
    """Determinants of closed braids from Burau matrices at t = -1."""
    for word in cert.necklaces(6):
        core = []
        for k, a in enumerate(word):
            core += [1] * a if k % 2 == 0 else [-2] * a
        trace = cert.trace_of(word)
        for m in range(-2, 3):
            twist = [1, 2] * (3 * m) if m >= 0 else [-2, -1] * (-3 * m)
            want = trace + 2 if m % 2 else trace - 2
            out.check(f'determinant_{"_".join(map(str, word))}_twist_{m}',
                      cert.link_det(3, twist + core) == want)
    for n in range(1, 8):
        root = (1 + math.sqrt(5)) / 2
        out.check(f'weaving_{n}',
                  cert.link_det(3, [1, -2] * n)
                  == round((root**n - root**-n)**2))
    square = [2, 3, 2] * 4
    out.check('square_of_twist', cert.image(5, square) == cert.eye(4))
    for n in range(1, 6):
        out.check(f'five_strands_{n}',
                  cert.link_det(5, (square + [-1, -4]) * n) == 0)


def comparison(out, c0):
    """The two numbers that compare the bound with 2 pi log d for d >= 3."""
    kappa = (1 + math.sqrt(7 / 3)) / 2
    term = 4 * c0 * math.log(kappa)
    reserve = (2 * math.pi - 2 * c0) * math.log(3)
    out.emit('kappaterm', f'{math.ceil(term * 100) / 100:.2f}')
    out.emit('pireserve', f'{math.floor(reserve * 100) / 100:.2f}')
    out.check('comparison', term + 1 / 4 < reserve)


def links(out, c0, vtet):
    """SnapPy volumes of closed 3-braids against both bounds."""
    path = Path(__file__).parent / 'figures' / 'braids.json'
    rows = json.loads(path.read_text())
    for word, m, det, volume in rows:
        size = math.sqrt(det) / 2
        bound = math.acosh(size) if m % 2 else math.asinh(size)
        name = f'{"_".join(map(str, word))}_twist_{m}'
        out.check(f'link_{name}', volume < 4 * c0 * bound)
        if det >= 3:
            out.check(f'log_{name}', volume < 2 * math.pi * math.log(det))
    out.emit('numlinks', len(rows))
    out.emit('firstpositive', math.floor(2 * 276.6 / (8 * vtet)) + 1)


def covers(out):
    """SnapPy volumes of the closures K_N and J_N of Section 9."""
    path = Path(__file__).parent / 'figures' / 'covers.json'
    for num, volume, half in json.loads(path.read_text()):
        out.check(f'double_cover_{num}', abs(volume - 2 * half) < 1e-9)


def main():
    out = Emitter()
    known, table = cert.load()
    out.check('table_bytes', known)
    out.check('table_shape', cert.check_shape(table))
    check = cert.Certificate(table)
    out.check('long_syllables', check.long_syllables())
    count, (worst, window) = check.windows()
    out.check('windows_counted', count == 6**6 - 1)
    out.check('windows_bounded', 200 * worst <= -cert.U)
    out.emit('numwindows', count)
    out.emit('margin', f'{math.floor(-worst / cert.U * 1e5) / 1e5:.5f}')
    out.emit('worstwindow', ','.join(map(str, window)))
    out.emit('vtet', fixed(check.v, 5))
    out.emit('czero', fixed(check.c0, 5))
    out.emit('twoczero', fixed(check.c0, 5, 2))
    inverse = cert.quo((cert.U, cert.U), check.c0)
    out.emit('ratiotorus', fixed(inverse, 4))
    half = cert.quo((cert.U // 2, cert.U // 2), check.c0)
    out.emit('ratiodisc', fixed(half, 4))
    out.check('below_two_pi', check.c0[1] < cert.PI[0])
    c0 = sum(check.c0) / 2 / cert.U
    bundles(out, c0, 10)
    comparison(out, c0)
    links(out, c0, check.v[0] / cert.U)
    covers(out)
    determinants(out)
    out.save()
    print(f'{count} windows, largest upper bound {float(worst) / cert.U:.6f}')
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
