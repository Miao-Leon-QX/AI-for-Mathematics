"""Integer arithmetic for OEIS A351871. Orbit indices start at zero."""

from math import gcd


def _integer(x: int, name: str, low: int) -> None:
    if type(x) is not int or x < low:
        raise ValueError(f"{name} must be an integer at least {low}")


def next_term(a: int, b: int) -> int:
    """Compute the next term after two positive inputs using exact division."""
    _integer(a, "a", 1)
    _integer(b, "b", 1)
    g = gcd(a, b)
    return g + (a + b) // g


def inspect_step(a: int, b: int) -> dict:
    """Inspect the signed identity and, when applicable, the bound and equality case."""
    z = next_term(a, b)
    m, M = sorted((a, b))
    g = gcd(a, b)
    left = g * (M + 1 - z)
    product = (g - 2) * (M - g)
    gap = M - m - g
    result = {
        "input": [a, b], "m": m, "M": M, "g": g, "z": z, "next_pair": [b, z],
        "identity_left": left, "product_summand": product, "gap_summand": gap,
        "identity_right": product + gap, "identity_holds": left == product + gap,
        "bound_applies": m < M and g >= 2,
    }
    if result["bound_applies"]:
        cap = M if M % 2 else M + 1
        result.update({
            "smallest_common_odd_cap": cap, "odd_cap_preserved": z <= cap,
            "at_most_M_plus_one": z <= M + 1, "exceeds_M": z > M,
            "overshoot_criterion": g == 2 and M == m + 2,
        })
    return result


def scan(limit: int) -> dict:
    """Enumerate each positive pair m < M <= limit once."""
    _integer(limit, "limit", 1)
    total = eligible = odd_max = actual = predicted = 0
    ident_err = cap_err = upper_err = iff_err = 0
    for M in range(2, limit + 1):
        for m in range(1, M):
            total += 1
            row = inspect_step(m, M)
            ident_err += not row["identity_holds"]
            if not row["bound_applies"]:
                continue
            eligible += 1
            odd_max += M % 2
            actual += row["exceeds_M"]
            predicted += row["overshoot_criterion"]
            iff_err += row["exceeds_M"] != row["overshoot_criterion"]
            cap_err += not row["odd_cap_preserved"]
            upper_err += not row["at_most_M_plus_one"]
    return {
        "limit": limit, "distinct_unordered_pairs": total, "eligible_pairs": eligible,
        "eligible_with_odd_max": odd_max, "observed_overshoots": actual, "predicted_overshoots": predicted,
        "identity_failures": ident_err, "odd_cap_failures": cap_err, "M_plus_one_failures": upper_err,
        "overshoot_criterion_failures": iff_err, "all_checks_pass": not any((ident_err, cap_err, upper_err, iff_err)),
    }


def orbit(a: int, b: int, steps: int) -> dict:
    """Trace up to steps transitions, stopping when an ordered pair repeats."""
    _integer(a, "a", 1)
    _integer(b, "b", 1)
    _integer(steps, "steps", 0)
    states = [[a, b]]
    seen = {(a, b): 0}
    for n in range(1, steps + 1):
        a, b = b, next_term(a, b)
        states.append([a, b])
        if (a, b) in seen:
            first = seen[(a, b)]
            return {"states": states, "transitions": n, "cycle": {
                "first_index": first, "repeat_index": n, "period": n - first,
            }}
        seen[(a, b)] = n
    return {"states": states, "transitions": steps, "cycle": None}
