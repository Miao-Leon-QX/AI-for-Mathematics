import argparse
from importlib.resources import files
import json

from . import a351871


def main() -> int:
    parser = argparse.ArgumentParser(prog="ai-for-math")
    commands = parser.add_subparsers(dest="entry", required=True)
    commands.add_parser("list", help="show entries in the collection")
    entry = commands.add_parser("a351871", help="the gcd recurrence in OEIS A351871")
    actions = entry.add_subparsers(dest="action", required=True)
    actions.add_parser("demo", help="show three worked examples")
    step = actions.add_parser("step", help="evaluate a single recurrence step")
    step.add_argument("a", type=int)
    step.add_argument("b", type=int)
    scan = actions.add_parser("scan", help="exhaust distinct unordered pairs up to a limit")
    scan.add_argument("--limit", type=int, default=100)
    orbit = actions.add_parser("orbit", help="trace ordered pairs until the step limit or recurrence")
    orbit.add_argument("a", type=int)
    orbit.add_argument("b", type=int)
    orbit.add_argument("--steps", type=int, default=25)
    args = parser.parse_args()
    if args.entry == "list":
        catalog = json.loads(files("ai_for_math").joinpath("catalog.json").read_text(encoding="utf-8"))
        for item in catalog:
            print(f"{item['id']}   {item['title']}")
        return 0
    try:
        if args.action == "demo":
            result = [a351871.inspect_step(a, b) for a, b in [(4, 6), (6, 10), (3, 9)]]
        elif args.action == "step":
            result = a351871.inspect_step(args.a, args.b)
        elif args.action == "scan":
            result = a351871.scan(args.limit)
        else:
            result = a351871.orbit(args.a, args.b, args.steps)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))
    return int(args.action == "scan" and not result["all_checks_pass"])


if __name__ == "__main__":
    raise SystemExit(main())
