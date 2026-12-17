"""Dyadic counts of signed adjacent pairs in A005590. Author: Qixin Miao.

Python 3.10+. Run without arguments for direct checks. The command
python3 examples.py --pair 2 -1 --width 12 uses the theorem alone.
No libraries outside the standard library are required.
"""
import argparse
from collections import Counter
import json
from math import comb, gcd
from pathlib import Path


def signature(i: int, j: int):
    """Return (first width m, denominator exponent d), or None if absent.

    The quotient step compresses consecutive subtractions. A strict exchange
    consumes an extra bit and reverses the sign at the seed.
    """
    x, y = i-j, i
    if (x, y) == (-1, 0):
        return 0, 0
    if (x, y) == (0, 1):
        return 1, 0
    if x*y <= 0 or gcd(x, y) != 1:
        return None
    negative = y < 0
    x, y = abs(x), abs(y)
    steps = turns = 0
    while x != y:
        if x < y:
            x, y = y, x
            turns += 1
        quotient = (x-1)//y
        x -= quotient*y
        steps += quotient
    return (2 + steps + turns + int(negative ^ bool(turns % 2)), steps+1)


def counts(i: int, j: int, width: int):
    """Coefficients through width of z^m / ((1-z-z^2)(1-z^2)^d)."""
    if width < 0:
        raise ValueError('width is nonnegative')
    s = signature(i, j)
    result = [0]*(width+1)
    if s is None or s[0] > width:
        return result
    m, depth = s
    # Coefficients of the even factor, then the Fibonacci recurrence.
    for k in range(m, width+1):
        delta = k-m
        source = 0
        if delta % 2 == 0:
            source = comb(depth + delta//2-1, delta//2) if depth else int(delta == 0)
        result[k] = source + (result[k-1] if delta >= 1 else 0) + (result[k-2] if delta >= 2 else 0)
    return result


def terms(last):
    a = [0, 1]
    for n in range(2, last+1):
        q, r = divmod(n, 2)
        a.append(a[q+1]-a[q] if r else a[q])
    return a[:last+1]


def compare_file(path):
    data = [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()
            if line.strip() and not line.lstrip().startswith('#')]
    if not data or [idx for idx, _ in data] != list(range(len(data))):
        raise ValueError('Expected consecutive rows from index zero')
    a = terms(len(data)-1)
    mismatch = [i for i, x in data if a[i] != x]
    if mismatch:
        raise ValueError(f'First mismatch at {mismatch[0]}')
    return {'source': 'https://oeis.org/A005590/b005590.txt',
            'indices': [0, len(data)-1], 'values_compared': len(data), 'mismatches': 0}


def survey():
    w = 16
    a = terms(3*2**w)
    first = {}
    for n in range(2**w):
        item = (a[n],a[n+1])
        if (a[3*n] == 0) != (item not in first) or (item not in first) != (n & (n//2) == 0):
            raise ArithmeticError(('first visit', n))
        first.setdefault(item, n)
    brute = [Counter(zip(a[:2**k], a[1:2**k+1])) for k in range(w+1)]
    f, g = 1, 2
    for k in range(w+1):
        if len(brute[k]) != f:
            raise ArithmeticError(('Fibonacci', k))
        f, g = g, f+g
    pairs = set(brute[-1]) | {(i,j) for i in range(-12,13) for j in range(-12,13)}
    for pair in sorted(pairs):
        expected = [c[pair] for c in brute]
        if counts(*pair, w) != expected:
            raise ArithmeticError(('profile', pair))
    phase_tests = 0
    for i in range(1,18):
        for j in range(1,18):
            for k in range(w+1):
                h = k if j < i else k-2
                rhs = brute[h][i,-j] if h >= 0 else 0
                if brute[k][i+j,i] != rhs:
                    raise ArithmeticError(('phase', i,j,k))
                phase_tests += 1
    for t in range(w-6):
        f, g = counts(1,-3-t,w), counts(2,1-2*t,w)
        if f[:t+7] != g[:t+7] or f[t+7] != g[t+7]+2:
            raise ArithmeticError(('sharpness', t))
    examples = []
    for i,j in [(2,-1),(3,2),(1,-1),(2,1),(1,-3),(2,-2)]:
        examples.append({'pair':[i,j], 'onset_and_depth':signature(i,j),
                         'widths_0_to_12':counts(i,j,12)})
    return {'max_width':w,'directly_enumerated_starting_indices':2**w,
            'first_visit_tests':len(range(2**w)), 'distinct_counts_by_width':[len(c) for c in brute],
            'distinct_observed_pairs':len(brute[-1]), 'pairs_tested':len(pairs),
            'coefficient_comparisons':(w+1)*len(pairs),'phase_comparisons':phase_tests,
            'sharpness_examples':w-6, 'mismatches':0, 'examples':examples}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--pair', nargs=2, type=int, metavar=('I','J'))
    mode.add_argument('--oeis', type=Path, metavar='BFILE')
    parser.add_argument('--width', type=int, default=12)
    args = parser.parse_args()
    if args.pair:
        res = {'pair':args.pair,'onset_and_depth':signature(*args.pair),
               'counts_from_width_zero':counts(*args.pair,args.width)}
    elif args.oeis:
        res = compare_file(args.oeis)
    else:
        res = survey()
    print(json.dumps(res,indent=2))


if __name__ == '__main__':
    main()
