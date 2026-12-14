"""Independent divisor computations and constructive examples for OEIS A143772."""

import argparse
import json
from math import gcd, isqrt, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % t for t in range(3, isqrt(n) + 1, 2))


def prime_in_progression(a, modulus, lower):
    """First prime congruent to a modulo modulus and strictly above lower."""
    if modulus <= 0 or gcd(a, modulus) != 1:
        raise ValueError("A positive modulus and a coprime residue are required.")
    x = lower + 1 + (a - lower - 1) % modulus
    while not prime(x):
        x += modulus
    return x


def evaluate(factors):
    """Compute the gcd directly over all divisors, including 1 and m."""
    check(all(prime(p) and e >= 1 for p, e in factors.items()), "Invalid factorization")
    m = prod(p**e for p, e in factors.items())
    divisors = [1]
    for p, e in factors.items():
        divisors = [d * p**j for d in divisors for j in range(e + 1)]
    value = 0
    for d in divisors:
        value = gcd(value, d + m // d)
    return dict(m=m, factors=sorted(factors.items()), omega=len(factors),
                divisor_count=len(divisors), value=value)


def construct(g, count, bound=0):
    """Return one composite with omega(m)=count, m>bound and G(m)=g."""
    if g <= 0 or count < 1 or bound < 0:
        raise ValueError("Use g >= 1, count >= 1, bound >= 0.")
    if count == 1:
        if g in (1, 2):
            p, e = (2 if g == 1 else 3), 2
        elif prime(g - 1):
            p, e = g - 1, 3
        else:
            raise ValueError("For one prime factor, g must be 1, 2, or p+1 with p prime.")
        while p**e <= bound:
            e += 2
        factors = {p: e}
    elif g in (1, 3):
        factors = {2: 2 if g == 1 else 3}
    elif g % 2 == 0:
        p = prime_in_progression(g * (2 * g + 3) - 1, g * (g + 1) * (g + 2), bound)
        q = prime_in_progression(g + 1, p + 1, p)
        factors = {p: 1, q: 2}
    else:
        raise ValueError("The only admissible odd values are 1 and 3.")
    while len(factors) < count:
        # Freshness only requires avoiding the existing prime factors.
        # Using max(factors) instead of the product keeps the search small.
        t = prime_in_progression(1, g, max(bound, max(factors)))
        factors[t] = 2
    result = evaluate(factors)
    check(result["m"] > bound and result["omega"] == count and result["value"] == g,
          "Witness verification failed")
    check(sum(factors.values()) >= 2, "Expected a composite")
    return result


def survey(limit):
    """Tabulate the defining sums independently of the update formula."""
    values = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for e in range(1, limit // d + 1):
            values[d * e] = gcd(values[d * e], d + e)
    omega = [0] * (limit + 1)
    primes = []
    for p in range(2, limit + 1):
        if omega[p] == 0:
            primes.append(p)
            for n in range(p, limit + 1, p):
                omega[n] += 1
    primeset = set(primes)
    total, single, updates, repeated, powers = 0, 0, 0, 0, 0
    for n in range(2, limit + 1):
        if n in primeset:
            check(values[n] == n + 1, f"Prime failure at {n}")
            continue
        total += 1
        g = values[n]
        check(g > 0 and (g % 2 == 0 or g in (1, 3)), f"Range failure at {n}")
        if omega[n] == 1:
            single += 1
            check(g in (1, 2) or g - 1 in primeset, f"Single-prime failure at {n}")
    for q in primes:
        if q*q > limit:
            break
        for m in range(1, limit // (q*q) + 1):
            check(values[m*q*q] == gcd(values[m], q*q-1), f"Update failure at {(m, q)}")
            updates += 1
            repeated += int(m % q == 0)
    for m in range(2, isqrt(limit) + 1):
        n, exponent = m*m, 2
        while n <= limit:
            expected = values[m] if exponent % 2 else gcd(m + 1, 2)
            check(values[n] == expected, f"Power failure at {(m, exponent)}")
            powers += 1
            n *= m
            exponent += 1
    grid = [(g, k) for g in (1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20)
            for k in range(1, 6) if k > 1 or g in (1, 2) or prime(g-1)]
    for g, k in grid:
        construct(g, k, 100)
    return dict(limit=limit, composites=total, single_prime_composites=single,
                prime_square_updates=updates, updates_with_q_dividing_m=repeated,
                power_cases=powers, constructed_and_recounted=len(grid),
                explicit_examples=[evaluate({109: 1, 11: 2}),
                                   evaluate({109: 1, 11: 2, 19: 2})],
                discrepancies=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=100_000)
    parser.add_argument("--witness", type=int, nargs=2, metavar=("G", "COUNT"))
    parser.add_argument("--bound", type=int, default=0)
    args = parser.parse_args()
    if args.limit < 2:
        parser.error("--limit must be at least 2")
    try:
        result = construct(*args.witness, args.bound) if args.witness else survey(args.limit)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
