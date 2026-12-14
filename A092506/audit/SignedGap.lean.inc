namespace A092506UploadAudit

def D (x : ℕ) : ℤ :=
  (3 * (x : ℤ) - 2) / 2 - (x.totient : ℤ) - ((x - 1).totient : ℤ)

theorem signed_gap {x : ℕ} (hx : 1 ≤ x) (d : ℕ) :
    D x = (d : ℤ) ↔ A092506.Gap x d := by
  unfold D A092506.Gap
  omega

def C (n : ℕ) : ℤ := (n : ℤ) - (n.totient : ℤ)

theorem C_eq_cost {n : ℕ} (hn : 0 < n) : C n = (A092506.cost n : ℤ) := by
  unfold C
  have := A092506.totient_add_cost hn
  omega

theorem odd_identity {r k m : ℕ} (hm : Odd m) (hr : r = 2 ^ k * m) :
    D (2*r+1) = C (2*r+1) - 1 + (2 : ℤ)^k * C m := by
  have hmp : 0 < m := by obtain ⟨a, ha⟩ := hm; omega
  have h := A092506.even_balance (k := k) hm
  rw [← hr] at h
  have hc : (2 : ℤ)^k * C m = ((2 ^ k * A092506.cost m : ℕ) : ℤ) := by
    simp only [C_eq_cost hmp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hc]
  unfold D C
  rw [Nat.add_sub_cancel]
  omega

theorem even_identity {r k m : ℕ} (hm : Odd m) (hr : r = 2 ^ k * m) :
    D (2*r) = C (2*r-1) + (2 : ℤ)^k * C m := by
  have hmp : 0 < m := by obtain ⟨a, ha⟩ := hm; omega
  have hrp : 0 < r := by rw [hr]; positivity
  have h := A092506.even_balance (k := k) hm
  rw [← hr] at h
  have hc : (2 : ℤ)^k * C m = ((2 ^ k * A092506.cost m : ℕ) : ℤ) := by
    simp only [C_eq_cost hmp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hc]
  unfold D C
  omega

theorem gap_zero (x : ℕ) (hx : 2 ≤ x) :
    D x = 0 ↔ x.Prime ∧ ∃ k : ℕ, x = 2 ^ k + 1 := by
  exact (signed_gap (by omega : 1 ≤ x) 0).trans (A092506.gap_zero_iff x (by omega))

theorem gap_one (x : ℕ) (hx : 2 ≤ x) :
    D x = 1 ↔
      (x.Prime ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ x = 2 * p + 1) ∨
      ((x - 1).Prime ∧ ∃ k : ℕ, x = 2 ^ k) := by
  exact (signed_gap (by omega : 1 ≤ x) 1).trans (A092506.gap_one_iff x (by omega))

theorem odd_gap_three (x : ℕ) (hx : 2 ≤ x) (ho : Odd x) :
    D x = 3 ↔ x = 19 := by
  obtain ⟨r, rfl⟩ := ho
  have h := (signed_gap (by omega : 1 ≤ 2 * r + 1) 3).trans (A092506.odd_gap_three_iff r)
  exact h.trans (by omega)

theorem general_bound (x d : ℕ) (hx : 2 ≤ x) (hd : 1 < d)
    (h1 : ∀ k : ℕ, d ≠ 2 ^ k) (h2 : ∀ k : ℕ, d - 1 ≠ 2 ^ k)
    (h : D x = (d : ℤ)) : x ≤ 2 * d ^ 2 + 1 := by
  exact A092506.bounded_gap hd h1 (fun k => by have := h2 k; omega)
    ((signed_gap (by omega : 1 ≤ x) d).1 h)

theorem gap_six (x : ℕ) (hx : 2 ≤ x) :
    D x = 6 ↔ x = 26 ∨ x = 37 := by
  exact (signed_gap (by omega : 1 ≤ x) 6).trans (A092506.gap_six_iff x (by omega))

end A092506UploadAudit

#print axioms A092506UploadAudit.signed_gap
#print axioms A092506UploadAudit.C_eq_cost
#print axioms A092506UploadAudit.odd_identity
#print axioms A092506UploadAudit.even_identity
#print axioms A092506UploadAudit.gap_zero
#print axioms A092506UploadAudit.gap_one
#print axioms A092506UploadAudit.odd_gap_three
#print axioms A092506UploadAudit.general_bound
#print axioms A092506UploadAudit.gap_six
