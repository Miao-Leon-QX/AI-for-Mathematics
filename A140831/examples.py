"""Construct and certify finite offset patterns for OEIS A140831 using exact integers."""

import argparse
from json import dumps
from math import isqrt


def next_prime(after: int) -> int:
    candidate = after + 1
    while any(candidate % d == 0 for d in range(2, isqrt(candidate) + 1)):
        candidate += 1
    return candidate


def combine(a: int, m: int, b: int, k: int) -> tuple[int, int]:
    """Combine x = a modulo m and x = b modulo k, with coprime moduli."""
    correction = (b - a) * pow(m, -1, k) % k
    return a + m * correction, m * k


def prime_power(n: int, prime: int) -> int:
    power = 1
    while n % prime == 0:
        n //= prime
        power *= prime
    return power


def construct(offsets: list[int], bound: int) -> dict:
    residue, modulus = 0, 1
    previous = 1
    pairs = []
    for offset in sorted(set(offsets)):
        p = next_prime(previous)
        q = next_prime(p)
        previous = q
        if q >= p * p:
            raise ArithmeticError("The prime pair must satisfy p < q < p^2")
        residue, modulus = combine(residue, modulus, -offset, p * p)
        residue, modulus = combine(residue, modulus, q - offset, q * q)
        pairs.append((offset, p, q))

    step = max(0, (bound - residue) // modulus + 1)
    start = residue + step * modulus
    terms = []
    for offset, p, q in pairs:
        n = start + offset
        p_power = prime_power(n, p)
        q_power = prime_power(n, q)
        if not (n % (p * p) == 0 and n % (q * q) == q and p_power > q_power == q):
            raise ArithmeticError(f"The certificate for offset {offset} failed")
        terms.append({"offset": offset, "n": n, "p": p, "q": q,
                      "maximal_p_power": p_power, "maximal_q_power": q_power})
    return {"strict_lower_bound": bound, "residue": residue, "modulus": modulus,
            "start": start, "terms": terms}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("offsets", nargs="*", type=int, default=[0, 1, 2])
    parser.add_argument("--bound", type=int, default=0)
    args = parser.parse_args()
    if args.bound < 0 or any(i < 0 for i in args.offsets):
        parser.error("the lower bound and offsets must be nonnegative integers")
    print(dumps(construct(args.offsets, args.bound), indent=2))


if __name__ == "__main__":
    main()
