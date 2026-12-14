import OMAStatements.S_oeis_a092506

/-!
# Fixed gaps in the adjacent totient equation of OEIS A092506

Qixin Miao (ORCID 0009-0003-8664-632X), with assistance from OpenAI Codex.

The starting point is Gauss's divisor sum. A composite integer n > 1 is at
most the square of the totient sum over its proper divisors. This gives
an explicit threshold for the classification of each fixed gap.
-/

namespace A092506

open Nat

/-- The cototient, expressed as a sum over proper divisors. -/
def cost (n : ℕ) : ℕ := n.properDivisors.sum Nat.totient

theorem totient_add_cost {n : ℕ} (hn : 0 < n) : n.totient + cost n = n := by
  have h := Nat.sum_totient n
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at h
  exact h

private theorem divisor_le_cost {n b : ℕ} (hb : b ∣ n) (hlt : b < n) : b ≤ cost n := by
  have sub := Nat.divisors_subset_properDivisors (by omega : n ≠ 0) hb hlt.ne
  calc
    b = b.divisors.sum Nat.totient := (Nat.sum_totient b).symm
    _ ≤ cost n := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

/-- Both complementary factors of a nontrivial factorization are bounded by cost. -/
theorem composite_le_cost_sq {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) :
    n ≤ cost n ^ 2 := by
  have hp : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp hc
  have htwo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  obtain ⟨b, h⟩ := Nat.minFac_dvd n
  have hb : b < n := by nlinarith
  have left := divisor_le_cost (Nat.minFac_dvd n) hp
  have right := divisor_le_cost (show b ∣ n from ⟨n.minFac, h.trans (Nat.mul_comm _ _)⟩) hb
  calc
    n = n.minFac * b := h
    _ ≤ cost n * cost n := Nat.mul_le_mul left right
    _ = cost n ^ 2 := (sq _).symm

/-- Separate the power of two once, retaining the full cost of the odd part. -/
theorem even_balance {k m : ℕ} (hm : Odd m) :
    (2 * (2 ^ k * m)).totient + 2 ^ k * cost m = 2 ^ k * m := by
  have hmpos : 0 < m := by obtain ⟨t, ht⟩ := hm; omega
  rw [← mul_assoc, ← pow_succ', Nat.totient_mul (hm.coprime_two_left.pow_left (k + 1)),
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp only [Nat.reduceSub, mul_one, ← Nat.mul_add, totient_add_cost hmpos]

/-- Exact additive identity for an even argument and a second positive argument. -/
theorem balance {k m y : ℕ} (hm : Odd m) (hy : 0 < y) :
    (2 * (2 ^ k * m)).totient + y.totient + (cost y + 2 ^ k * cost m) =
      2 ^ k * m + y := by
  have h := even_balance (k := k) hm
  have ht := totient_add_cost hy
  omega

/-- The odd part is 1 at zero loss and an odd prime at a positive loss. -/
def profile (r g : ℕ) : Prop :=
  (g = 0 ∧ ∃ k : ℕ, r = 2 ^ k) ∨
    (∃ k p : ℕ, g = 2 ^ k ∧ r = g * p ∧ p.Prime ∧ Odd p)

private theorem cost_prime {p : ℕ} (hp : p.Prime) : cost p = 1 := by
  have h := totient_add_cost hp.pos
  rw [Nat.totient_prime hp] at h
  have := hp.two_le
  omega

/-- Above the square threshold the two cototient contributions force a prime
second argument and a restricted odd part of r. No adjacency is required. -/
theorem pair_iff (r y g : ℕ) (hr : g ^ 2 < r) (hy : (g + 1) ^ 2 < y) :
    (2 * r).totient + y.totient + g + 1 = r + y ↔ y.Prime ∧ profile r g := by
  have hy1 : 1 < y := by
    have hpos : 0 < (g + 1) ^ 2 := by positivity
    omega
  constructor
  · intro eq
    obtain ⟨k, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r ≠ 0)
    have hbal := balance (k := k) hm (by omega : 0 < y)
    rw [← hfac] at hbal
    have split : cost y + 2 ^ k * cost m = g + 1 := by omega
    have yp : y.Prime := by
      by_contra hc
      have small := (composite_le_cost_sq hy1 hc).trans
        (Nat.pow_le_pow_left (by omega : cost y ≤ g + 1) 2)
      omega
    rw [cost_prime yp] at split
    have gval : g = 2 ^ k * cost m := by omega
    refine ⟨yp, ?_⟩
    by_cases hm1 : m = 1
    · subst m
      have hzero : cost 1 = 0 := by simpa using totient_add_cost (by decide : 0 < 1)
      exact Or.inl ⟨by simp [gval, hzero], k, by simpa using hfac⟩
    · have hmpos : 0 < m := by obtain ⟨t, ht⟩ := hm; omega
      have mp : m.Prime := by
        by_contra hc
        have bound := composite_le_cost_sq (by omega : 1 < m) hc
        have scale : 2 ^ k ≤ (2 ^ k : ℕ) ^ 2 := by
          have h : 0 < (2 ^ k : ℕ) := by positivity
          nlinarith
        apply (not_le_of_gt hr)
        calc
          r = 2 ^ k * m := hfac
          _ ≤ (2 ^ k) ^ 2 * cost m ^ 2 := Nat.mul_le_mul scale bound
          _ = g ^ 2 := by rw [gval, mul_pow]
      rw [cost_prime mp, mul_one] at gval
      exact Or.inr ⟨k, m, gval, by rw [gval, ← hfac], mp, hm⟩
  · rintro ⟨yp, hprof⟩
    rw [Nat.totient_prime yp]
    rcases hprof with ⟨rfl, k, rfl⟩ | ⟨k, p, rfl, rfl, hp, hodd⟩
    · rw [← _root_.pow_succ', Nat.totient_prime_pow_succ Nat.prime_two]
      omega
    · have he := even_balance (k := k) hodd
      rw [cost_prime hp, mul_one] at he
      omega

/-- Placing the gap on the left avoids truncated subtraction at x = 1. -/
def Gap (x d : ℕ) : Prop :=
  x.totient + (x - 1).totient + d = (3 * x - 2) / 2

theorem odd_gap_iff (r d : ℕ) (hr : d ^ 2 < r) :
    Gap (2 * r + 1) d ↔ (2 * r + 1).Prime ∧ profile r d := by
  have hy : (d + 1) ^ 2 < 2 * r + 1 := by
    have h : 2 * d ≤ d ^ 2 + 1 := by
      rcases d with _ | t
      · decide
      · nlinarith [Nat.zero_le (t ^ 2)]
    nlinarith [Nat.succ_le_of_lt hr]
  rw [← pair_iff r (2 * r + 1) d hr hy]
  unfold Gap
  rw [Nat.add_sub_cancel]
  omega

theorem even_gap_iff (r g : ℕ) (hr : (g + 1) ^ 2 < r) :
    Gap (2 * r) (g + 1) ↔ (2 * r - 1).Prime ∧ profile r g := by
  have hsmall : g ^ 2 < r := lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ g) 2) hr
  have hy : (g + 1) ^ 2 < 2 * r - 1 := by omega
  rw [← pair_iff r (2 * r - 1) g hsmall hy]
  unfold Gap
  omega

private theorem zero_profile (r : ℕ) : profile r 0 ↔ ∃ k : ℕ, r = 2 ^ k := by
  simp [profile, Ne.symm (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]

private theorem one_profile (r : ℕ) : profile r 1 ↔ r.Prime ∧ Odd r := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, p, _, eq, hp, ho⟩)
    · omega
    · rw [one_mul] at eq
      exact eq.symm ▸ (show p.Prime ∧ Odd p from ⟨hp, ho⟩)
  · rintro ⟨hp, ho⟩
    exact Or.inr ⟨0, r, by simp, by simp, hp, ho⟩

/-- Complete classification of the first positive gap, including small inputs. -/
theorem gap_one_iff (x : ℕ) (hx : 1 ≤ x) :
    Gap x 1 ↔
      (x.Prime ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ x = 2 * p + 1) ∨
      ((x - 1).Prime ∧ ∃ k : ℕ, x = 2 ^ k) := by
  by_cases hs : x ≤ 3
  · have hnot : ¬ Gap x 1 := by unfold Gap; interval_cases x <;> decide
    have he : ∀ k : ℕ, 2 ^ k ≠ 3 := by
      rintro (_ | k)
      · decide
      · rw [pow_succ]; omega
    have hodd : ¬ (x.Prime ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ x = 2 * p + 1) := by
      rintro ⟨_, p, hp, _, hy⟩
      have := hp.two_le
      omega
    have hev : ¬ ((x - 1).Prime ∧ ∃ k : ℕ, x = 2 ^ k) := by
      rintro ⟨hp, k, heq⟩
      have := hp.two_le
      exact he k (by omega)
    simp only [hnot, hodd, hev, or_self]
  rcases Nat.even_or_odd' x with ⟨r, rfl | rfl⟩
  · rw [show (1 : ℕ) = 0 + 1 by rfl, even_gap_iff r 0 (by omega), zero_profile]
    constructor
    · rintro ⟨hp, k, hk⟩
      exact Or.inr ⟨hp, k + 1, by rw [hk, pow_succ]; omega⟩
    · rintro (⟨_, p, _, _, h⟩ | ⟨hp, k, hk⟩)
      · omega
      · refine ⟨hp, ?_⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rw [odd_gap_iff r 1 (by omega), one_profile]
    constructor
    · rintro ⟨hp, hr, ho⟩
      exact Or.inl ⟨hp, r, hr, ho, rfl⟩
    · rintro (⟨hp, p, hpp, hpo, eq⟩ | ⟨_, k, hk⟩)
      · have : r = p := by omega
        subst p
        exact ⟨hp, hpp, hpo⟩
      · cases k with
        | zero => rw [pow_zero] at hk; omega
        | succ k => rw [pow_succ] at hk; omega

private theorem even_no_zero {r : ℕ} (hr : 1 < r) : ¬ Gap (2 * r) 0 := by
  obtain ⟨k, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r ≠ 0)
  have h := even_balance (k := k) hm
  rw [← hfac] at h
  have := Nat.totient_lt (2 * r - 1) (by omega)
  unfold Gap
  omega

theorem gap_zero_iff (x : ℕ) (hx : 1 ≤ x) :
    Gap x 0 ↔ x.Prime ∧ ∃ k : ℕ, x = 2 ^ k + 1 := by
  by_cases hs : x ≤ 2
  · interval_cases x
    · simp [Gap]
    · exact ⟨fun _ => ⟨Nat.prime_two, 0, rfl⟩, fun _ => by unfold Gap; decide⟩
  rcases Nat.even_or_odd' x with ⟨r, rfl | rfl⟩
  · refine ⟨fun h => (even_no_zero (by omega) h).elim, ?_⟩
    rintro ⟨_, k, hk⟩
    cases k with
    | zero => rw [pow_zero] at hk; omega
    | succ k => rw [pow_succ] at hk; omega
  · rw [odd_gap_iff r 0 (by omega), zero_profile]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rw [hk, pow_succ]; omega⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => rw [pow_zero] at hk; omega
      | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩

/-- If neither d nor d-1 is a power of two, all solutions are bounded. -/
theorem bounded_gap {x d : ℕ} (hd : 1 < d)
    (hpow : ∀ k : ℕ, d ≠ 2 ^ k) (hsucc : ∀ k : ℕ, d ≠ 2 ^ k + 1)
    (hx : Gap x d) : x ≤ 2 * d ^ 2 + 1 := by
  by_contra! hlarge
  rcases Nat.even_or_odd' x with ⟨r, rfl | rfl⟩
  · obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [Nat.succ_eq_add_one] at hlarge
    have ht := ((even_gap_iff r g (by omega)).mp hx).2
    rcases ht with ⟨h, _⟩ | ⟨k, _, h, _⟩
    · omega
    · exact hsucc k (by omega)
  · have ht := ((odd_gap_iff r d (by omega)).mp hx).2
    rcases ht with ⟨h, _⟩ | ⟨k, _, h, _⟩
    · omega
    · exact hpow k h

private theorem small_power {k : ℕ} (h : 2 ^ k < 8) : k < 3 := by
  by_contra! hlarge
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
  omega

/-- At the boundary r = d² the odd classification can fail. -/
theorem odd_gap_three_iff (r : ℕ) : Gap (2 * r + 1) 3 ↔ r = 9 := by
  by_cases small : r ≤ 9
  · unfold Gap
    interval_cases r <;> decide
  have hnot : ¬ profile r 3 := by
    rintro (⟨h, _⟩ | ⟨k, _, h, _⟩)
    · omega
    · have hk := small_power (k := k) (by omega)
      interval_cases k <;> norm_num at h
  rw [odd_gap_iff r 3 (by omega)]
  simp [hnot, show r ≠ 9 by omega]

/-- The gap-six equation has exactly two positive solutions. -/
theorem gap_six_iff (x : ℕ) (hx : 1 ≤ x) : Gap x 6 ↔ x = 26 ∨ x = 37 := by
  have bound : Gap x 6 → x ≤ 73 := by
    apply bounded_gap (d := 6) (by decide)
    · intro k h
      have hk := small_power (k := k) (by omega)
      interval_cases k <;> norm_num at h
    · intro k h
      have hk := small_power (k := k) (by omega)
      interval_cases k <;> norm_num at h
  by_cases small : x ≤ 73
  · unfold Gap
    interval_cases x <;> decide
  · exact ⟨fun h => (small (bound h)).elim, fun h => by omega⟩

end A092506

theorem OMA.solution : type_of% @OMA.S_oeis_a092506.main := by
  ext x
  change (1 ≤ x ∧ x.totient + (x - 1).totient = (3 * x - 2) / 2) ↔
    x.Prime ∧ ∃ k : ℕ, x = 2 ^ k + 1
  exact ⟨fun ⟨hx, h⟩ => (A092506.gap_zero_iff x hx).1 h,
    fun h => ⟨h.1.pos, (A092506.gap_zero_iff x h.1.pos).2 h⟩⟩
