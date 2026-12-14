"""Check archive integrity, recorded proof evidence and the finite gap-six table.

Uses only the Python standard library. For full proof replay run verify_lean.py.
"""

import csv
from hashlib import sha256
import io
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(name):
    return json.loads((EVIDENCE / name).read_text(encoding="utf-8"))


def gap_six_table():
    def phi(n):
        return sum(gcd(t, n) == 1 for t in range(1, n + 1))

    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["x", "phi_x", "phi_x_minus_1", "floor_target", "gap", "is_gap_six"])
    hits = []
    for x in range(2, 2 * 6**2 + 2):
        a, b = phi(x), phi(x - 1)
        target = (3 * x - 2) // 2
        d = target - a - b
        writer.writerow([x, a, b, target, d, int(d == 6)])
        if d == 6:
            hits.append(x)
    require(hits == [26, 37], "Gap-six check failed.")
    return buf.getvalue().encode("utf-8")


def main():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    require(manifest, "Empty checksum manifest.")
    for entry in manifest:
        digest, name = entry.split("  ", 1)
        path = (ROOT / name).resolve()
        require(path.is_relative_to(ROOT), "Invalid archive path.")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"Checksum mismatch for {name}")
    provenance = read_json("provenance.json")
    data = read_json("verification.json")
    verdict = read_json("official-verdict.json")
    proof = (ROOT / "proofs/oeis-a092506.lean").read_bytes()
    supplement = (ROOT / "audit/SignedGap.lean.inc").read_bytes()
    require(sha256(proof).hexdigest() == data["proof_sha256"] == provenance["sha256"],
            "Proof hash mismatch.")
    require(verdict["ok"] and verdict["verdict"] == "accepted" and
            verdict["type"] == "proof" and not verdict["errors"] and
            verdict["decl"] == data["target"] == "OMA.S_oeis_a092506.main" and
            data["checker_exit_status"] == 0, "Unexpected checker report.")
    signed = data["signed_integer_audit"]
    require(sha256(proof + b"\n" + supplement).hexdigest() == signed["combined_sha256"],
            "Unexpected signed proof input.")
    require(len(data["direct_audit"]) == 13 and len(signed["declarations"]) == 9,
            "Unexpected number of axiom reports.")
    for audit in [data["direct_audit"], signed["declarations"]]:
        for name, axioms in audit.items():
            require(set(axioms) == {"propext", "Classical.choice", "Quot.sound"},
                    f"Unexpected axiom report for {name}")
    require(gap_six_table() == (EVIDENCE / "gap-six.csv").read_bytes(),
            "Finite table differs from direct computation.")
    print(f"Verified {len(manifest)} checksums and the recorded 13 + 9 axiom reports.")
    print("Direct totient counts on 2 <= x <= 73 give gap six exactly at 26 and 37.")
    print("For a fresh run of the Lean kernel, use python3 verify_lean.py.")


if __name__ == "__main__":
    main()
