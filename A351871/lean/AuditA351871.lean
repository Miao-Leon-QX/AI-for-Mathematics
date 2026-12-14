import AIMath.A351871.OneStep

open AIForMath.A351871

example (m M : ℕ) (hm : 0 < m) (hlt : m < M) (hg : 2 ≤ m.gcd M) :
    nextTerm m M ≤ M + 1 ∧ (M < nextTerm m M ↔ m.gcd M = 2 ∧ M = m + 2) :=
  bound_and_overshoot_iff hm hlt hg

example (m M B : ℕ) (hm : 0 < m) (hlt : m < M) (hg : 2 ≤ m.gcd M)
    (hMB : M ≤ B) (hB : Odd B) : nextTerm m M ≤ B :=
  preserves_odd_cap hm hlt hg hMB hB

#print axioms AIForMath.A351871.difference_identity
#print axioms AIForMath.A351871.bound_and_overshoot_iff
#print axioms AIForMath.A351871.preserves_odd_cap
