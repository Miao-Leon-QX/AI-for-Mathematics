import Mathlib

/- The recurrence and bit predicate follow the public statement by @rabdelaal
   in Open Math Agents PR 4253. The target theorem is not imported. -/
namespace SignedInput

def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => if Even (n + 2) then a ((n + 2) / 2) else a ((n + 1) / 2 + 1) - a ((n + 1) / 2)

/-- `n` is a Fibbinary number (A003714): no two adjacent `1` bits. -/
def IsFibbinary (n : ℕ) : Prop := Nat.land n (n / 2) = 0

end SignedInput

/-!
# Signed adjacent values of OEIS A005590

Author: Qixin Miao
OpenAI Codex assisted with the derivation, implementation and testing.
The zero-set question is due to Ralf Stephan. See Loning and OMA PR 27204
for the earlier adjacent-value analysis. The main objects here are the
dyadic counting series of individual signed pairs.
-/

namespace SignedFibers
open SignedInput
open PowerSeries

theorem bit0 (n : ℕ) : a (2*n) = a n := by
  by_cases h : n = 0
  · subst n; rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [show 2 * (m+1) = (m+m)+2 by omega, a, if_pos (show Even (m+m+2) from ⟨m+1, by omega⟩)]
  congr 1
  omega

theorem bit1 (n : ℕ) : a (2*n+1) = a (n+1) - a n := by
  by_cases h : n = 0
  · subst n; norm_num [a]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hn : ¬ Even (m+m+1+2) := by
    rintro ⟨k,hk⟩
    omega
  rw [show 2*(m+1)+1 = m+m+1+2 by omega, a, if_neg hn,
      show (m+m+1+1)/2 = m+1 by omega]

def u (n : ℕ) : ℤ := a n - a (n+1)

theorem left (n : ℕ) : u (2*n) = u n + a n := by
  unfold u
  rw [bit0, bit1]
  omega

theorem right (n : ℕ) : u (2*n+1) = -a n ∧ a (2*n+1) = -u n := by
  unfold u
  rw [show 2*n+1+1 = 2*(n+1) by omega, bit0, bit1]
  omega

def Cone (x y : ℤ) : Prop :=
  (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

theorem support (n : ℕ) : Cone (u n) (a n) ∧ Nat.gcd (u n).natAbs (a n).natAbs = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; norm_num [Cone,u,a]
    obtain ⟨hc,hg⟩ := ih (n/2) (by omega)
    unfold Cone at *
    by_cases he : n % 2 = 0
    ·
      have hh : (u (n/2) + a (n/2)).natAbs = (u (n/2)).natAbs + (a (n/2)).natAbs := by omega
      generalize hx : n/2 = m at *
      rw [show n = 2*m by omega, left, bit0, hh, Nat.gcd_add_self_left, hg]
      omega
    · generalize hx : n/2 = m at *
      rw [show n = 2*m+1 by omega, (right m).1, (right m).2,
        Int.natAbs_neg, Int.natAbs_neg, Nat.gcd_comm, hg]
      omega

theorem no_01 (n : ℕ) : a (4*n+1) ≠ 0 := by
  have hc := (support n).1
  unfold Cone at hc
  rw [show 4*n+1 = 2*(2*n)+1 by omega, (right _).2, left]
  omega

theorem pair_11 (n : ℕ) : a (4*n+3) = a n := by
  rw [show 4*n+3 = 2*(2*n+1)+1 by omega, (right _).2, (right _).1, neg_neg]

theorem sparse_bits (n : ℕ) :
    IsFibbinary n ↔ IsFibbinary (n/2) ∧ (n%2 = 0 ∨ n/2%2 = 0) := by
  unfold IsFibbinary
  change (n &&& (n/2)) = 0 ↔ (n/2 &&& (n/2/2)) = 0 ∧ _
  have hd := Nat.and_div_two (a := n) (b := n/2)
  have hm := Nat.and_mod_two_eq_one (a := n) (b := n/2)
  omega

theorem triple (n : ℕ) : a (3*n) = 0 ↔ IsFibbinary n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; exact iff_of_true (by simp [a]) rfl
    rw [sparse_bits n]
    by_cases h : n%2 = 0
    · rw [show 3*n = 2*(3*(n/2)) by omega, bit0, ih _ (by omega)]
      simp [h]
    by_cases g : n/2%2 = 0
    · rw [show 3*n = 4*(3*(n/2/2))+3 by omega, pair_11, ih _ (by omega),
        sparse_bits (n/2)]
      simp [g]
    · rw [show 3*n = 4*(3*(n/4)+2)+1 by omega]
      simp [h, g, no_01]

/-- Number of indices strictly below 2^k in the specified signed state. -/
def hits (x y : ℤ) (k : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (2^k), if u n = x ∧ a n = y then (1 : ℤ) else 0

theorem adjacent (x y : ℤ) (k : ℕ) :
    hits x y k =
    ∑ n ∈ Finset.range (2^k), if a n = y ∧ a (n+1) = y-x then (1 : ℤ) else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [u]
  split_ifs <;> omega

theorem split_sum (f : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), f i =
    ∑ i ∈ Finset.range m, f (2*i) + ∑ i ∈ Finset.range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem hits_succ (x y : ℤ) (k : ℕ) :
    hits x y (k+1) = hits (x-y) y k + hits (-y) (-x) k := by
  unfold hits
  rw [pow_succ', split_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [left, bit0]
    split_ifs <;> omega
  · apply Finset.sum_congr rfl
    intro i _
    rw [(right i).1, (right i).2]
    split_ifs <;> omega

noncomputable def F (x y : ℤ) : PowerSeries ℤ := PowerSeries.mk (hits x y)

theorem coeff_F (x y : ℤ) (k : ℕ) : coeff k (F x y) = hits x y k := by
  rw [F, coeff_mk]

theorem outside {x y : ℤ} (h : ¬ Cone x y ∨ Nat.gcd x.natAbs y.natAbs ≠ 1) :
    F x y = 0 := by
  apply PowerSeries.ext
  intro k
  rw [map_zero, coeff_F]
  apply Finset.sum_eq_zero
  intro n _
  apply if_neg
  rintro ⟨rfl,rfl⟩
  exact h.elim (fun hn => hn (support n).1) (fun hn => hn (support n).2)

theorem transfer (x y : ℤ) :
    F x y = (if x = -1 ∧ y = 0 then 1 else 0) + X * (F (x-y) y + F (-y) (-x)) := by
  apply PowerSeries.ext
  rintro (_ | k)
  · simp only [map_add, coeff_zero_X_mul, add_zero, coeff_F]
    rw [hits, pow_zero, Finset.sum_range_one]
    split <;> simp_all [u, a, eq_comm]
  · rw [map_add, ← pow_one (X : PowerSeries ℤ), coeff_X_pow_mul, map_add,
        coeff_F, coeff_F, coeff_F, hits_succ]
    split <;> simp [coeff_one]

noncomputable def B : PowerSeries ℤ := 1-X-X^2
noncomputable def D : PowerSeries ℤ := 1-X^2

theorem boundary : B * F (-1) 0 = 1 ∧ F 0 1 = X * F (-1) 0 := by
  have h1 := transfer 0 1
  have hz : F (-1) 1 = 0 := outside (Or.inl (by unfold Cone; omega))
  norm_num [hz] at h1
  have h2 := transfer (-1) 0
  norm_num [h1] at h2
  exact ⟨by unfold B; linear_combination h2, h1⟩

theorem flip {x y : ℤ} (h : (0 < x ∧ x < y) ∨ (y ≤ x ∧ x < 0)) :
    F x y = X * F (-y) (-x) := by
  have hz : F (x-y) y = 0 := outside (Or.inl (by unfold Cone; omega))
  rw [transfer, if_neg (by omega), hz, zero_add, zero_add]

theorem descent {x y : ℤ} (h : (0 < y ∧ y < x) ∨ (x < y ∧ y < 0) ∨ (x = 1 ∧ y = 1)) :
    D * F x y = X * F (x-y) y := by
  have rev : F (-y) (-x) = X * F x y := by
    rw [flip (x := -y) (y := -x) (by omega), neg_neg, neg_neg]
  have h1 := transfer x y
  rw [if_neg (by omega), zero_add, rev] at h1
  unfold D
  linear_combination h1

/-- Counting series indexed by the actual adjacent entries. -/
noncomputable def P (i j : ℤ) := F (i-j) i

theorem P_count (i j : ℤ) (k : ℕ) :
    coeff k (P i j) =
      ∑ n ∈ Finset.range (2^k), if a n = i ∧ a (n+1) = j then (1 : ℤ) else 0 := by
  rw [P, coeff_F, adjacent, sub_sub_cancel]

theorem D_ne : D ≠ 0 := by
  intro h
  have e := congrArg constantCoeff h
  simp [D] at e

/-- An identity between two different adjacent-value counts.
At the diagonal the delay changes by exactly two binary places. -/
theorem phase (i j : ℤ) (hi : 0 < i) (hj : 0 < j) :
    P (i+j) i = if j < i then P i (-j) else X^2 * P i (-j) := by
  have l : D * F (i+j) i = X * F j i := by
    rw [descent (by omega), add_sub_cancel_left]
  have r : D * F j (i+j) = X^2 * F (-i) (-j) := by
    rw [flip (by omega), ← mul_assoc, mul_comm D, mul_assoc,
        descent (x := -(i+j)) (y := -j) (by omega),
        show -(i+j) - -j = -i by omega]
    ring
  unfold P
  rw [add_sub_cancel_left, sub_neg_eq_add]
  split
  · apply mul_left_cancel₀ D_ne
    rw [r, l, flip (x := j) (y := i) (by omega)]
    ring
  · apply mul_left_cancel₀ D_ne
    rw [r, mul_left_comm D, l, flip (x := -i) (y := -j) (by omega), neg_neg, neg_neg]

theorem same_counts {i j : ℤ} (hj : 0 < j) (h : j < i) (k : ℕ) :
    coeff k (P (i+j) i) = coeff k (P i (-j)) := by
  rw [phase i j (by omega) hj, if_pos h]

theorem delayed_counts {i j : ℤ} (hi : 0 < i) (h : i ≤ j) (k : ℕ) :
    coeff (k+2) (P (i+j) i) = coeff k (P i (-j)) := by
  rw [phase i j hi (by omega), if_neg (by omega), coeff_X_pow_mul]

/-- The denominator is cleared so that all equalities live over the integers. -/
def Law (f : PowerSeries ℤ) (d m : ℕ) : Prop := B * D^d * f = X^m

/-- Reading a derivation upwards is a subtractive Euclidean algorithm.
The last three indices encode denominator depth and the two signed onsets. -/
inductive Trace : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | seed : Trace 1 1 1 2 3
  | grow {x y d p q : ℕ} : Trace x y d p q → Trace (x+y) y (d+1) (p+1) (q+1)
  | turn {x y d p q : ℕ} : Trace x y d p q → Trace y (x+y) (d+1) (q+2) (p+2)

theorem trace_facts {x y d p q : ℕ} (t : Trace x y d p q) :
    0 < x ∧ 0 < y ∧ Nat.gcd x y = 1 ∧ (p+1 = q ∨ q+1 = p) := by
  induction t with
  | seed => decide
  | grow _ ih => rw [Nat.gcd_add_self_left]; omega
  | turn _ ih => rw [Nat.gcd_add_self_right, Nat.gcd_comm]; omega

theorem path (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : Nat.gcd x y = 1) :
    ∃ d p q, Trace x y d p q := by
  by_cases h : x = y
  · subst y
    rw [Nat.gcd_self] at hc
    subst x
    exact ⟨1, 2, 3, .seed⟩
  by_cases g : y < x
  · obtain ⟨d,p,q,t⟩ := path (x-y) y (by omega) hy (by rw [Nat.gcd_sub_self_left g.le, hc])
    exact ⟨_, _, _, by simpa only [Nat.sub_add_cancel g.le] using t.grow⟩
  · have e : x < y := by omega
    obtain ⟨d,p,q,t⟩ := path (y-x) x (by omega) hx
      (by rw [Nat.gcd_sub_self_left e.le, Nat.gcd_comm, hc])
    exact ⟨_, _, _, by simpa only [Nat.sub_add_cancel e.le] using t.turn⟩
termination_by x+y

theorem law_step {f g : PowerSeries ℤ} {d m k : ℕ} (h : Law f d m)
    (e : D * g = X^k * f) : Law g (d+1) (m+k) := by
  unfold Law at *
  calc
    _ = B * D^d * (D*g) := by rw [pow_succ]; ring
    _ = (B * D^d * f) * X^k := by rw [e]; ring
    _ = _ := by rw [h, pow_add]

theorem law_shift {f : PowerSeries ℤ} {d m : ℕ} (h : Law f d m) :
    Law (X*f) d (m+1) := by
  unfold Law at *
  rw [mul_left_comm, h, pow_succ']

theorem law_grow (x y : ℤ) (hc : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0))
    {d m : ℕ} (h : Law (F x y) d m) : Law (F (x+y) y) (d+1) (m+1) := by
  apply law_step h
  rw [descent (by omega), add_sub_cancel_right, pow_one]

theorem seed_law : Law (F 1 1) 1 2 := by
  have h : Law (F (-1) 0) 0 0 := by simpa [Law] using boundary.1
  apply law_step (k := 2) h
  rw [descent (by omega), sub_self, boundary.2]
  ring

theorem signed_law {x y d p q : ℕ} (t : Trace x y d p q) :
    Law (F x y) d p ∧ Law (F (-↑x) (-↑y)) d q := by
  induction t with
  | seed =>
    simp only [Nat.cast_one]
    refine ⟨seed_law, ?_⟩
    rw [flip (by omega), neg_neg]
    exact law_shift seed_law
  | @grow x y d p q t ih =>
    have hp := trace_facts t
    rw [Nat.cast_add, neg_add]
    exact ⟨law_grow _ _ (by omega) ih.1, law_grow _ _ (by omega) ih.2⟩
  | @turn x y d p q t ih =>
    have hp := trace_facts t
    rw [Nat.cast_add]
    constructor
    · rw [flip (by omega), neg_add]
      exact law_shift (law_grow _ _ (by omega) ih.2)
    · rw [flip (by omega), neg_neg, neg_neg]
      exact law_shift (law_grow _ _ (by omega) ih.1)

theorem B_ne : B ≠ 0 := by
  intro h
  have e := boundary.1
  rw [h,zero_mul] at e
  exact zero_ne_one e

theorem law_unique {f g : PowerSeries ℤ} {d m : ℕ} (hf : Law f d m) (hg : Law g d m) :
    f = g := by
  exact mul_left_cancel₀ (mul_ne_zero B_ne (pow_ne_zero d D_ne)) (hf.trans hg.symm)

/-- The two possible signs have the same profile up to one bit of delay. -/
theorem sign_delay {x y d p q : ℕ} (t : Trace x y d p q) :
    F (-↑x) (-↑y) = X * F x y ∨ F x y = X * F (-↑x) (-↑y) := by
  obtain ⟨hp,hq⟩ := signed_law t
  rcases (trace_facts t).2.2.2 with h|h
  · subst q; exact Or.inl (law_unique hq (law_shift hp))
  · subst p; exact Or.inr (law_unique hp (law_shift hq))

theorem classified (x y : ℤ) :
    (∃ d m, Law (F x y) d m) ↔ Cone x y ∧ Nat.gcd x.natAbs y.natAbs = 1 := by
  constructor
  · rintro ⟨d,m,h⟩
    by_contra hbad
    have hz : F x y = 0 := outside (by tauto)
    unfold Law at h
    rw [hz, mul_zero] at h
    exact pow_ne_zero m PowerSeries.X_ne_zero h.symm
  · rintro ⟨hc,hg⟩
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨0,0, by simpa [Law] using boundary.1⟩
    · rw [boundary.2]
      have h : Law (F (-1) 0) 0 0 := by simpa [Law] using boundary.1
      exact ⟨0,1,law_shift h⟩
    · obtain ⟨d,p,q,h⟩ := path x.natAbs y.natAbs (by omega) (by omega) hg
      have l := (signed_law h).1
      rw [show (x.natAbs : ℤ) = x by omega, show (y.natAbs : ℤ) = y by omega] at l
      exact ⟨d,p,l⟩
    · obtain ⟨d,p,q,h⟩ := path x.natAbs y.natAbs (by omega) (by omega) hg
      have l := (signed_law h).2
      rw [show -(x.natAbs : ℤ) = x by omega, show -(y.natAbs : ℤ) = y by omega] at l
      exact ⟨d,q,l⟩

def Opening (f : PowerSeries ℤ) (d m : ℕ) : Prop :=
  (∀ k < m, coeff k f = 0) ∧ coeff m f = 1 ∧ coeff (m+1) f = 1 ∧ coeff (m+2) f = (d : ℤ)+2

theorem lift_opening {f : PowerSeries ℤ} {d m : ℕ} (h : Opening (D*f) d m) :
    Opening f (d+1) m := by
  have rec' (k : ℕ) : coeff k (D*f) = coeff k f - if 2 ≤ k then coeff (k-2) f else 0 := by
    rw [D, sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  obtain ⟨hz,h0,h1,h2⟩ := h
  have before (k : ℕ) (hk : k < m) : coeff k f = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have e := hz k hk
      rw [rec'] at e
      split at e
      · rw [ih (k-2) (by omega) (by omega)] at e
        omega
      · omega
  have same (k : ℕ) (hk : k < m+2) : coeff k (D*f) = coeff k f := by
    rw [rec']
    split
    · rw [before (k-2) (by omega), sub_zero]
    · rw [sub_zero]
  rw [same m (by omega)] at h0
  rw [same (m+1) (by omega)] at h1
  rw [rec', if_pos (by omega), Nat.add_sub_cancel, h0] at h2
  exact ⟨before,h0,h1,by omega⟩

theorem opening {f : PowerSeries ℤ} {d m : ℕ} (h : Law f d m) : Opening f d m := by
  induction d generalizing f with
  | zero =>
    have he : Law (X^m * F (-1) 0) 0 m := by
      unfold Law
      rw [pow_zero, mul_one, mul_left_comm, boundary.1, mul_one]
    rw [law_unique h he]
    have base : coeff 0 (F (-1) 0) = 1 ∧ coeff 1 (F (-1) 0) = 1 ∧ coeff 2 (F (-1) 0) = 2 := by
      simp only [coeff_F]
      norm_num [hits, Finset.sum_range_succ, u, a]
    refine ⟨fun k hk => ?_, ?_, ?_, ?_⟩
    · rw [coeff_X_pow_mul', if_neg (by omega)]
    · rw [coeff_X_pow_mul', if_pos (by omega), Nat.sub_self, base.1]
    · rw [add_comm m, coeff_X_pow_mul, base.2.1]
    · rw [add_comm m, coeff_X_pow_mul, base.2.2]
      norm_num
  | succ d ih =>
    apply lift_opening
    apply ih
    unfold Law at *
    rw [pow_succ, ← mul_assoc, mul_assoc] at h
    exact h

theorem recover {f g : PowerSeries ℤ} {d e m n : ℕ} (hf : Law f d m) (hg : Law g e n) :
    f = g ↔ m = n ∧ d = e := by
  constructor
  · rintro rfl
    obtain ⟨bf,hf0,_,hf2⟩ := opening hf
    obtain ⟨bg,hg0,_,hg2⟩ := opening hg
    have eq : m = n := by
      rcases lt_trichotomy m n with h|h|h
      · have := bg m h; omega
      · exact h
      · have := bf n h; omega
    subst n
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,rfl⟩
    exact law_unique hf hg

theorem occurs (x y : ℤ) :
    (∃ n, u n = x ∧ a n = y) ↔ Cone x y ∧ Nat.gcd x.natAbs y.natAbs = 1 := by
  constructor
  · rintro ⟨n,rfl,rfl⟩; exact support n
  · intro hc
    obtain ⟨d,m,h⟩ := (classified x y).mpr hc
    have h1 := (opening h).2.1
    rw [coeff_F] at h1
    by_contra hn
    have h0 : hits x y m = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      exact if_neg (fun e => hn ⟨n,e⟩)
    omega

theorem adjacent_iff (i j : ℤ) :
    (∃ n, a n = i ∧ a (n+1) = j) ↔ Cone (i-j) i ∧ Nat.gcd (i-j).natAbs i.natAbs = 1 := by
  rw [← occurs]
  apply exists_congr
  intro n
  unfold u
  omega

/-- First nonzero coefficient occurs at width m. -/
def First (f : PowerSeries ℤ) (m : ℕ) : Prop :=
  (∀ k < m, coeff k f = 0) ∧ coeff m f ≠ 0

theorem identify (i j : ℤ) {m : ℕ} (h : First (P i j) m) :
    ∃ d, Law (P i j) d m ∧ coeff (m+2) (P i j) = (d : ℤ)+2 := by
  have good : Cone (i-j) i ∧ Nat.gcd (i-j).natAbs i.natAbs = 1 := by
    by_contra bad
    have hz : P i j = 0 := outside (by tauto)
    exact h.2 (by rw [hz, map_zero])
  obtain ⟨d,k,hk⟩ := (classified _ _).mpr good
  change Law (P i j) d k at hk
  obtain ⟨hb,he,_,hl⟩ := opening hk
  rcases lt_trichotomy m k with hl'|rfl|hl'
  · exact (h.2 (hb _ hl')).elim
  · exact ⟨d,hk,hl⟩
  · have := h.1 _ hl'
    omega

/-- Two observed data determine the entire infinite sequence of counts. -/
theorem reconstruction (i j r s : ℤ) {m : ℕ}
    (h : First (P i j) m) (g : First (P r s) m) :
    (∀ k, coeff k (P i j) = coeff k (P r s)) ↔
      coeff (m+2) (P i j) = coeff (m+2) (P r s) := by
  refine ⟨fun e => e _, fun e => ?_⟩
  obtain ⟨d,hd,hv⟩ := identify i j h
  obtain ⟨l,hl,hw⟩ := identify r s g
  have eq : d = l := by omega
  subst l
  rw [law_unique hd hl]
  exact fun _ => rfl

theorem shifted_family (t : ℕ) :
    Law (P 1 (-3-(t:ℤ))) (4+t) (5+t) ∧ Law (P 2 (1-2*(t:ℤ))) (2+t) (5+t) := by
  have h : Law (F (4+(t:ℤ)) 1) (4+t) (5+t) ∧
      Law (F (1+2*(t:ℤ)) 2) (2+t) (5+t) := by
    induction t with
    | zero =>
      have e := (signed_law Trace.seed.grow.grow.grow).1
      have f := (signed_law Trace.seed.turn).1
      norm_num at e f ⊢
      exact ⟨e,f⟩
    | succ t ih =>
      have e := law_grow (4+(t:ℤ)) 1 (by omega) ih.1
      have f := law_grow (1+2*(t:ℤ)) 2 (by omega) ih.2
      rw [Nat.cast_succ, ← add_assoc, show 1+2*((t:ℤ)+1) = (1+2*(t:ℤ))+2 by ring]
      exact ⟨e,f⟩
  rw [P,P, show 1-(-3-(t:ℤ)) = 4+(t:ℤ) by ring,
    show 2-(1-2*(t:ℤ)) = 1+2*(t:ℤ) by ring]
  exact h

/-- A sharp obstruction at every onset m ≥ 5. -/
theorem sharpness (t : ℕ) :
    let f := P 1 (-3-(t:ℤ))
    let g := P 2 (1-2*(t:ℤ))
    First f (5+t) ∧ First g (5+t) ∧
    (∀ k ≤ 5+t+1, coeff k f = coeff k g) ∧
    coeff (5+t+2) f = coeff (5+t+2) g + 2 := by
  dsimp only
  obtain ⟨u1,u2,u3,u4⟩ := opening (shifted_family t).1
  obtain ⟨v1,v2,v3,v4⟩ := opening (shifted_family t).2
  refine ⟨⟨u1,by omega⟩,⟨v1,by omega⟩,?_,by omega⟩
  intro k hk
  rcases lt_trichotomy k (5+t) with e|e|e
  · rw [u1 k e, v1 k e]
  · rw [e,u2,v2]
  · rw [show k = 5+t+1 by omega,u3,v3]

/-! Canonical representatives of the adjacent pairs. -/

def pair (n : ℕ) := (a n, a (n+1))

theorem pair_eq (i j : ℕ) : pair i = pair j ↔ u i = u j ∧ a i = a j := by
  simp only [pair, Prod.mk.injEq, u]
  omega

theorem pair_zero (i j : ℕ) : pair (2*i) = pair (2*j) ↔ pair i = pair j := by
  rw [pair_eq, left, left, bit0, bit0, pair_eq]
  omega

theorem pair_one (i j : ℕ) : pair (2*i+1) = pair (2*j+1) ↔ pair i = pair j := by
  rw [pair_eq, (right i).1, (right j).1, (right i).2, (right j).2, pair_eq]
  omega

theorem erase_ones (i : ℕ) : pair (4*i+3) = pair i := by
  rw [show 4*i+3 = 2*(2*i+1)+1 by omega, pair_eq, (right (2*i+1)).1, (right (2*i+1)).2,
    (right i).1, (right i).2, neg_neg, neg_neg]
  exact ⟨rfl,rfl⟩

theorem separated (i j : ℕ) : pair (2*i) ≠ pair (4*j+1) := by
  have hi := (support i).1
  have hj := (support j).1
  unfold Cone at hi hj
  rw [show 4*j+1 = 2*(2*j)+1 by omega, Ne, pair_eq, (right _).1,
      (right _).2, left, left, bit0, bit0]
  omega

theorem fib0 (i : ℕ) : IsFibbinary (2*i) ↔ IsFibbinary i := by
  rw [sparse_bits (2*i)]
  simp

theorem fib01 (i : ℕ) : IsFibbinary (4*i+1) ↔ IsFibbinary i := by
  rw [sparse_bits (4*i+1), show (4*i+1)/2 = 2*i by omega, fib0]
  simp

theorem sparse_form (n : ℕ) (h : IsFibbinary n) :
    (∃ j, n = 2*j ∧ IsFibbinary j) ∨ (∃ j, n = 4*j+1 ∧ IsFibbinary j) := by
  by_cases e : n%2 = 0
  · exact Or.inl ⟨n/2,by omega,((sparse_bits _).mp h).1⟩
  · have h' := (sparse_bits _).mp h
    exact Or.inr ⟨n/4,by omega,(fib01 _).mp (by rwa [show 4*(n/4)+1=n by omega])⟩

theorem canonical (n : ℕ) : ∃ m ≤ n, IsFibbinary m ∧ pair m = pair n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; exact ⟨0,le_rfl,rfl,rfl⟩
    by_cases e : n%2 = 0
    · obtain ⟨m,le,sp,eq⟩ := ih (n/2) (by omega)
      refine ⟨2*m,by omega,(fib0 _).mpr sp,?_⟩
      exact ((pair_zero _ _).mpr eq).trans (congrArg pair (by omega))
    obtain ⟨m,le,sp,eq⟩ := ih (n/4) (by omega)
    by_cases g : n%4 = 1
    · refine ⟨4*m+1,by omega,(fib01 _).mpr sp,?_⟩
      rw [show 4*m+1 = 2*(2*m)+1 by omega,
          show n = 2*(2*(n/4))+1 by omega, pair_one, pair_zero]
      exact eq
    · refine ⟨m,by omega,sp,?_⟩
      exact eq.trans ((erase_ones _).symm.trans (congrArg pair (by omega)))

theorem sparse_inj (m n : ℕ) (hm : IsFibbinary m) (hn : IsFibbinary n)
    (eq : pair m = pair n) : m = n := by
  by_cases hz : m+n = 0
  · omega
  rcases sparse_form m hm with ⟨i,rfl,si⟩ | ⟨i,rfl,si⟩ <;>
    rcases sparse_form n hn with ⟨j,rfl,sj⟩ | ⟨j,rfl,sj⟩
  · have := sparse_inj i j si sj ((pair_zero i j).mp eq)
    omega
  · exact (separated i j eq).elim
  · exact (separated j i eq.symm).elim
  · rw [show 4*i+1 = 2*(2*i)+1 by omega, show 4*j+1 = 2*(2*j)+1 by omega,
        pair_one, pair_zero] at eq
    have := sparse_inj i j si sj eq
    omega
termination_by m+n
decreasing_by all_goals omega

/-- First occurrences of adjacent pairs are exactly the zero witnesses at triple index. -/
theorem first_visit (n : ℕ) : a (3*n) = 0 ↔ ∀ m < n, pair m ≠ pair n := by
  rw [triple]
  constructor
  · intro hn m lt eq
    obtain ⟨s,le,hs,e⟩ := canonical m
    have := sparse_inj s n hs hn (e.trans eq)
    omega
  · intro h
    obtain ⟨s,le,hs,e⟩ := canonical n
    rcases le.eq_or_lt with he|hl
    · exact he ▸ hs
    · exact (h s hl e).elim

open scoped Classical in
noncomputable def sparseCount (k : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (2^k), if IsFibbinary n then (1:ℤ) else 0

theorem sparse_rec (k : ℕ) :
    sparseCount (k+2) = sparseCount (k+1) + sparseCount k := by
  classical
  unfold sparseCount
  rw [pow_succ' 2 (k+1),split_sum]
  simp only [fib0]
  congr 1
  rw [pow_succ' 2 k,split_sum]
  have not11 (i : ℕ) : ¬ IsFibbinary (2*(2*i+1)+1) := by
    rw [sparse_bits]
    omega
  have yes (i : ℕ) : IsFibbinary (2*(2*i)+1) ↔ IsFibbinary i := by
    rw [show 2*(2*i)+1 = 4*i+1 by omega, fib01]
  simp only [not11, yes, if_false, Finset.sum_const_zero, add_zero]

theorem sparse_fib (k : ℕ) : sparseCount k = (Nat.fib (k+2) : ℤ) := by
  match k with
  | 0 =>
    have h : IsFibbinary 0 := rfl
    rw [sparseCount, pow_zero, Finset.sum_range_one, if_pos h]
    norm_num [Nat.fib_add_two]
  | 1 =>
    have h : IsFibbinary 0 := rfl
    have h1 : IsFibbinary 1 := rfl
    rw [sparseCount, pow_one, Finset.sum_range_succ, Finset.sum_range_one, if_pos h, if_pos h1]
    norm_num [Nat.fib_add_two]
  | k+2 =>
    rw [sparse_rec, sparse_fib (k+1), sparse_fib k, Nat.fib_add_two (n := k+2)]
    push_cast
    ring

/-- Exact number of different ordered pairs in a dyadic prefix. -/
theorem distinct_pairs (k : ℕ) :
    ((Finset.range (2^k)).image pair).card = Nat.fib (k+2) := by
  classical
  let S := (Finset.range (2^k)).filter IsFibbinary
  have im : (Finset.range (2^k)).image pair = S.image pair := by
    ext v
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨m,le,h,e⟩ := canonical n
      exact ⟨m,⟨by omega,h⟩,e⟩
    · rintro ⟨n,⟨h,_⟩,e⟩; exact ⟨n,h,e⟩
  have hin : Set.InjOn pair S := by
    intro m hm n hn eq
    exact sparse_inj m n (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hn).2 eq
  rw [im, Finset.card_image_of_injOn hin]
  have eq := sparse_fib k
  rw [sparseCount, Finset.sum_boole] at eq
  exact_mod_cast eq

end SignedFibers

#print axioms SignedFibers.bit0
#print axioms SignedFibers.bit1
#print axioms SignedFibers.left
#print axioms SignedFibers.right
#print axioms SignedFibers.support
#print axioms SignedFibers.no_01
#print axioms SignedFibers.pair_11
#print axioms SignedFibers.sparse_bits
#print axioms SignedFibers.triple
#print axioms SignedFibers.adjacent
#print axioms SignedFibers.split_sum
#print axioms SignedFibers.hits_succ
#print axioms SignedFibers.coeff_F
#print axioms SignedFibers.outside
#print axioms SignedFibers.transfer
#print axioms SignedFibers.boundary
#print axioms SignedFibers.flip
#print axioms SignedFibers.descent
#print axioms SignedFibers.P_count
#print axioms SignedFibers.D_ne
#print axioms SignedFibers.phase
#print axioms SignedFibers.same_counts
#print axioms SignedFibers.delayed_counts
#print axioms SignedFibers.trace_facts
#print axioms SignedFibers.path
#print axioms SignedFibers.law_step
#print axioms SignedFibers.law_shift
#print axioms SignedFibers.law_grow
#print axioms SignedFibers.seed_law
#print axioms SignedFibers.signed_law
#print axioms SignedFibers.B_ne
#print axioms SignedFibers.law_unique
#print axioms SignedFibers.sign_delay
#print axioms SignedFibers.classified
#print axioms SignedFibers.lift_opening
#print axioms SignedFibers.opening
#print axioms SignedFibers.recover
#print axioms SignedFibers.occurs
#print axioms SignedFibers.adjacent_iff
#print axioms SignedFibers.identify
#print axioms SignedFibers.reconstruction
#print axioms SignedFibers.shifted_family
#print axioms SignedFibers.sharpness
#print axioms SignedFibers.pair_eq
#print axioms SignedFibers.pair_zero
#print axioms SignedFibers.pair_one
#print axioms SignedFibers.erase_ones
#print axioms SignedFibers.separated
#print axioms SignedFibers.fib0
#print axioms SignedFibers.fib01
#print axioms SignedFibers.sparse_form
#print axioms SignedFibers.canonical
#print axioms SignedFibers.sparse_inj
#print axioms SignedFibers.first_visit
#print axioms SignedFibers.sparse_rec
#print axioms SignedFibers.sparse_fib
#print axioms SignedFibers.distinct_pairs
