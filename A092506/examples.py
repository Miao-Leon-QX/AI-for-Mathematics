"""Independent sieve checks of the exact and fixed-gap theorems for OEIS A092506."""

import argparse
import json
from math import gcd, isqrt


def totient_sieve(limit):
    phi = list(range(limit + 1))
    for p in range(2, limit + 1):
        if phi[p] == p:
            for multiple in range(p, limit + 1, p):
                phi[multiple] -= phi[multiple] // p
    return phi


def prime_sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[0:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = bytes((limit - p * p) // p + 1)
    return prime


def is_power_of_two(n):
    return n > 0 and n & (n - 1) == 0


def check(limit):
    phi = totient_sieve(limit)
    prime = prime_sieve(limit)
    direct_limit = min(1000, limit)
    for n in range(1, direct_limit + 1):
        direct = sum(gcd(k, n) == 1 for k in range(n))
        if phi[n] != direct:
            raise ArithmeticError(f"Direct totient check failed at {n}")

    zero, odd_three, six = [], [], []
    gap_one_count = 0
    above_threshold = 0
    for x in range(2, limit + 1):
        d = (3 * x - 2) // 2 - phi[x] - phi[x - 1]
        if d < 0:
            raise ArithmeticError(f"Negative gap at {x}")
        r = x // 2
        odd = x % 2 == 1
        y = x if odd else x - 1
        if (d == 0) != bool(prime[x] and is_power_of_two(x - 1)):
            raise ArithmeticError(f"Gap-zero classification failed at {x}")
        one_case = (odd and prime[x] and prime[r] and r % 2 == 1) or (
            not odd and is_power_of_two(x) and prime[x - 1]
        )
        if (d == 1) != bool(one_case):
            raise ArithmeticError(f"Gap-one classification failed at {x}")
        if d == 0:
            zero.append(x)
        if d == 1:
            gap_one_count += 1
        if odd and d == 3:
            odd_three.append(x)
        if d == 6:
            six.append(x)

        if x >= 3 and x > 2 * d * d + 1:
            above_threshold += 1
            if not prime[y]:
                raise ArithmeticError(f"Expected a prime odd argument at {x}")
            scale = r & -r
            odd_part = r // scale
            if odd_part > 1 and not prime[odd_part]:
                raise ArithmeticError(f"Composite odd part at {x}")
            expected = (0 if odd else 1) + (0 if odd_part == 1 else scale)
            if d != expected:
                raise ArithmeticError(f"Fixed-gap classification failed at {x}")
    if odd_three != [n for n in (19,) if n <= limit]:
        raise ArithmeticError("Unexpected odd solution at gap three")
    if six != [n for n in (26, 37) if n <= limit]:
        raise ArithmeticError("Unexpected solution at gap six")
    return {
        "interval_inclusive": [2, limit],
        "totient_values_compared_with_direct_gcd_count": direct_limit,
        "integers_checked": limit - 1,
        "gap_zero_solutions_in_interval": zero,
        "gap_one_count_in_interval": gap_one_count,
        "odd_gap_three_solutions_in_interval": odd_three,
        "gap_six_solutions_in_interval": six,
        "cases_above_uniform_threshold": above_threshold,
        "disagreements": 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1_000_000)
    options = parser.parse_args()
    if options.limit < 2:
        parser.error("--limit must be at least 2")
    print(json.dumps(check(options.limit), indent=2))
