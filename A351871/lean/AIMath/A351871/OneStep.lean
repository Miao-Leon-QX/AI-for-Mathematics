import Mathlib

namespace AIForMath.A351871

/-- The next term after the two consecutive inputs. -/
def nextTerm (m M : ℕ) : ℕ :=
  m.gcd M + (m + M) / m.gcd M

/-- Integer subtraction preserves the sign of the increment. -/
theorem difference_identity (m M : ℕ) :
    (m.gcd M : ℤ) * ((M : ℤ) + 1 - (nextTerm m M : ℤ)) =
      ((m.gcd M : ℤ) - 2) * ((M : ℤ) - (m.gcd M : ℤ)) +
      ((M : ℤ) - (m : ℤ) - (m.gcd M : ℤ)) := by
  let g := m.gcd M
  have hd : g ∣ m + M :=
    Nat.dvd_add (Nat.gcd_dvd_left m M) (Nat.gcd_dvd_right m M)
  have hnat : nextTerm m M * g = g * g + (m + M) := by
    change (g + (m + M) / g) * g = _
    rw [Nat.add_mul, Nat.div_mul_cancel hd]
  have h : (nextTerm m M : ℤ) * (g : ℤ) =
      (g : ℤ) * (g : ℤ) + ((m : ℤ) + (M : ℤ)) := by exact_mod_cast hnat
  change (g : ℤ) * ((M : ℤ) + 1 - (nextTerm m M : ℤ)) =
    ((g : ℤ) - 2) * ((M : ℤ) - (g : ℤ)) + ((M : ℤ) - (m : ℤ) - (g : ℤ))
  linear_combination -h

/-- A nonunit step increases the larger distinct input exactly for consecutive
even inputs. In that case the increase is one. -/
theorem bound_and_overshoot_iff {m M : ℕ} (hm : 0 < m) (hlt : m < M)
    (hg : 2 ≤ m.gcd M) :
    nextTerm m M ≤ M + 1 ∧ (M < nextTerm m M ↔ m.gcd M = 2 ∧ M = m + 2) := by
  let g := m.gcd M
  let z := nextTerm m M
  change 2 ≤ g at hg
  change z ≤ M + 1 ∧ (M < z ↔ g = 2 ∧ M = m + 2)
  have hgm : g ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m M)
  have hdiv : g ∣ M - m := Nat.dvd_sub (Nat.gcd_dvd_right m M) (Nat.gcd_dvd_left m M)
  have hgap : g ≤ M - m := Nat.le_of_dvd (by omega) hdiv
  have hpos : (0 : ℤ) < (g : ℤ) := by omega
  have hu : 0 ≤ (g : ℤ) - 2 := by omega
  have hv : 0 < (M : ℤ) - (g : ℤ) := by omega
  have hw : 0 ≤ (M : ℤ) - (m : ℤ) - (g : ℤ) := by omega
  have hp := mul_nonneg hu hv.le
  have eqn : (g : ℤ) * ((M : ℤ) + 1 - (z : ℤ)) =
      ((g : ℤ) - 2) * ((M : ℤ) - (g : ℤ)) + ((M : ℤ) - (m : ℤ) - (g : ℤ)) :=
    difference_identity m M
  have hbound : (z : ℤ) ≤ (M : ℤ) + 1 := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg hpos (show (M : ℤ) + 1 - (z : ℤ) < 0 by omega)
    omega
  refine ⟨by exact_mod_cast hbound, ?_⟩
  constructor
  · intro hz
    have heq : (M : ℤ) + 1 - (z : ℤ) = 0 := by omega
    rw [heq, mul_zero] at eqn
    have hprod : ((g : ℤ) - 2) * ((M : ℤ) - (g : ℤ)) = 0 := by omega
    have htwo := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hv)
    constructor <;> omega
  · rintro ⟨htwo, hdiff⟩
    have ge : (g : ℤ) = 2 := by exact_mod_cast htwo
    have wzero : (M : ℤ) - (m : ℤ) - (g : ℤ) = 0 := by omega
    rw [wzero, ge] at eqn
    norm_num at eqn
    omega

/-- Any common odd upper bound is preserved under these hypotheses. -/
theorem preserves_odd_cap {m M B : ℕ} (hm : 0 < m) (hlt : m < M)
    (hg : 2 ≤ m.gcd M) (hle : M ≤ B) (hB : Odd B) : nextTerm m M ≤ B := by
  obtain ⟨hbound, overshoot⟩ := bound_and_overshoot_iff hm hlt hg
  by_contra! h
  obtain ⟨hg2, _⟩ := overshoot.mp (by omega)
  have hd := Nat.gcd_dvd_right m M
  rw [hg2] at hd
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ := hB
  omega

end AIForMath.A351871
