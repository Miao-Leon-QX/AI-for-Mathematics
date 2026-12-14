import OMAStatements.S_oeis_a143772
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic

/-!
# OEIS A143772: square multiplication and prescribed prime support

Qixin Miao (ORCID 0009-0003-8664-632X), with assistance from OpenAI Codex.

The prime-square update holds even at primes already dividing the argument.
We realize every positive even value on numbers of the form p * q^2,
then increase the number of distinct prime factors without changing the value.
-/

namespace A143772

open OMA.S_oeis_a143772

def Squares (g m : ℕ) : Prop := ∀ d : ℕ, d ∣ m → d ^ 2 ≡ 1 [MOD g]

theorem criterion {g m : ℕ} (hm : 0 < m) :
    g ∣ value m ↔ g ∣ m + 1 ∧ Squares g m := by
  constructor
  · intro h
    have hall (d : ℕ) (hd : d ∣ m) : g ∣ d + m / d :=
      h.trans (Finset.gcd_dvd (Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩))
    have h1 : g ∣ m + 1 := by simpa [add_comm] using hall 1 (one_dvd _)
    refine ⟨h1, fun d hd => ?_⟩
    have ht : g ∣ d ^ 2 + m := by
      have he : d * (d + m / d) = d ^ 2 + m := by
        rw [mul_add, Nat.mul_div_cancel' hd, pow_two]
      rw [← he]
      exact dvd_mul_of_dvd_right (hall d hd) d
    exact Nat.ModEq.add_right_cancel' m
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans
        (Nat.modEq_zero_iff_dvd.mpr (show g ∣ 1 + m by rwa [add_comm])).symm)
  · rintro ⟨h1, hsq⟩
    apply Finset.dvd_gcd
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have ht : d ^ 2 * (m / d) + d = d * (m + 1) := by
      rw [pow_two, mul_assoc, Nat.mul_div_cancel' hdv, mul_add, mul_one]
    have he := ((hsq d hdv).mul_right (m / d)).add_right d
    rw [ht, one_mul, add_comm (m / d)] at he
    exact (he.dvd_iff (dvd_refl g)).mp (dvd_mul_of_dvd_right h1 d)

theorem squares_mul {g a b : ℕ} : Squares g (a * b) ↔ Squares g a ∧ Squares g b := by
  constructor
  · intro h
    exact ⟨fun d hd => h d (hd.trans (dvd_mul_right _ _)),
      fun d hd => h d (hd.trans (dvd_mul_left _ _))⟩
  · rintro ⟨ha, hb⟩ d hd
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hd
    rw [mul_pow]
    simpa only [one_mul] using (ha x hx).mul (hb y hy)

theorem square_test {g m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    g ∣ value (m * n ^ 2) ↔ g ∣ value m ∧ Squares g n := by
  rw [criterion (by positivity), criterion hm, squares_mul, pow_two, squares_mul]
  have key (h : Squares g n) : g ∣ m * (n * n) + 1 ↔ g ∣ m + 1 := by
    have he := ((h n (dvd_refl n)).mul_left m).add_right 1
    rw [pow_two, mul_one] at he
    exact he.dvd_iff (dvd_refl g)
  exact ⟨fun ⟨h, hm', hn', _⟩ => ⟨⟨(key hn').mp h, hm'⟩, hn'⟩,
    fun ⟨⟨h, hm'⟩, hn'⟩ => ⟨(key hn').mpr h, hm', hn', hn'⟩⟩

theorem squares_prime {g p : ℕ} (hp : p.Prime) :
    Squares g p ↔ g ∣ p ^ 2 - 1 := by
  have he : p ^ 2 ≡ 1 [MOD g] ↔ g ∣ p ^ 2 - 1 := by
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_le)]
  constructor
  · exact fun h => he.mp (h p (dvd_refl _))
  · intro h d hd
    rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
    · rw [one_pow]
    · exact he.mpr h

theorem prime_square_update {m q : ℕ} (hm : 0 < m) (hq : q.Prime) :
    value (m * q ^ 2) = Nat.gcd (value m) (q ^ 2 - 1) := by
  have hh (g : ℕ) : g ∣ value (m * q ^ 2) ↔ g ∣ Nat.gcd (value m) (q ^ 2 - 1) := by
    rw [square_test hm hq.pos, squares_prime hq, Nat.dvd_gcd_iff]
  exact Nat.dvd_antisymm ((hh _).mp (dvd_refl _)) ((hh _).mpr (dvd_refl _))

theorem prime_value {p : ℕ} (hp : p.Prime) : value p = p + 1 := by
  apply Nat.dvd_antisymm
  · exact ((criterion hp.pos).mp (dvd_refl _)).1
  · apply Finset.dvd_gcd
    intro d hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mem_divisors hd) with rfl | rfl
    · simp [add_comm]
    · rw [Nat.div_self hp.pos]

theorem odd_power (m k : ℕ) (hm : 0 < m) : value (m ^ (2*k + 1)) = value m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2*k+1) + 2 by omega, pow_add]
    apply Nat.dvd_antisymm
    · have h := ((square_test (show 0 < m ^ (2*k+1) by positivity) hm).mp
        (dvd_refl _)).1
      rwa [ih] at h
    · apply (square_test (by positivity) hm).mpr
      rw [ih]
      exact ⟨dvd_refl _, ((criterion hm).mp (dvd_refl _)).2⟩

theorem even_power (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    value (m ^ (2*k)) = Nat.gcd (m+1) 2 := by
  have hev : value 1 = 2 := by decide
  rw [mul_comm 2 k, pow_mul, ← one_mul ((m ^ k) ^ 2)]
  have aux (g : ℕ) : g ∣ value (1 * (m ^ k) ^ 2) ↔ g ∣ Nat.gcd (m+1) 2 := by
    rw [square_test (by decide) (by positivity), hev, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨h2, hs⟩
      refine ⟨?_, h2⟩
      have h := hs m (dvd_pow_self m hk.ne')
      have e : m ^ 2 ≡ m [MOD 2] := by
        simp only [pow_two, Nat.ModEq, Nat.mul_mod m m 2]
        rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h]
      have f : m ≡ 1 [MOD g] := (e.of_dvd h2).symm.trans h
      exact ((f.add_right 1).dvd_iff (dvd_refl g)).mpr h2
    · rintro ⟨h1,h2⟩
      refine ⟨h2, ?_⟩
      intro d hd
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
      · simp [Nat.ModEq, Nat.mod_one]
      have ho : Odd m := by rw [Nat.odd_iff]; omega
      have hdodd := (show Odd (m ^ k) from ho.pow).of_dvd_nat hd
      have : Odd (d ^ 2) := hdodd.pow
      exact (Nat.odd_iff.mp this : d ^ 2 % 2 = 1)
  exact Nat.dvd_antisymm ((aux _).mp (dvd_refl _)) ((aux _).mpr (dvd_refl _))

/-- The full range restriction, valid even without a compositeness assumption. -/
theorem range_bound {m : ℕ} (hm : 0 < m) :
    Even (value m) ∨ value m = 1 ∨ value m = 3 := by
  rcases Nat.even_or_odd m with he | ho
  · have hs := ((criterion hm).mp (dvd_refl _)).2 2 (even_iff_two_dvd.mp he)
    have hd : value m ∣ 3 :=
      (Nat.modEq_iff_dvd' (show 1 ≤ 2 ^ 2 by decide)).mp hs.symm
    exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp hd)
  · left
    rw [even_iff_two_dvd]
    apply Finset.dvd_gcd
    intro d hd
    have h := Nat.dvd_of_mem_divisors hd
    exact ((ho.of_dvd_nat h).add_odd (ho.of_dvd_nat (Nat.div_dvd_of_dvd h))).two_dvd

private lemma cop_complement {a b n t : ℕ} (h : a + b = n * t) (hb : b.Coprime n) :
    a.Coprime n := by
  have hx : Nat.gcd a n ∣ a + b := by
    rw [h]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have hy := (Nat.dvd_add_right (Nat.gcd_dvd_left a n)).mp hx
  have hz := Nat.dvd_gcd hy (Nat.gcd_dvd_right a n)
  rw [hb.gcd_eq_one] at hz
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hz)

private lemma congruent_add {a b n t : ℕ} (h : a = b + n * t) : a ≡ b [MOD n] := by
  rw [h, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- A single polynomial residue for the first prime. -/
theorem seed_prime (g B : ℕ) (hg : 0 < g) (he : Even g) :
    ∃ p > B, p.Prime ∧ (g+1).Coprime (p+1) ∧
      Nat.gcd (p+1) (g * (g+2)) = g := by
  let a := g * (2*g+3) - 1
  have ha : a + 1 = g * (2*g+3) := Nat.sub_add_cancel (show 0 < g * (2*g+3) by positivity)
  have c0 : a.Coprime g := cop_complement ha (Nat.coprime_one_left _)
  have c1 : a.Coprime (g+1) := by
    have haux : a + 2 = (g+1) * (2*g+1) := by nlinarith
    exact cop_complement haux (Nat.coprime_two_left.mpr he.add_one)
  have c2 : a.Coprime (g+2) := by
    have haux : a = 1 + (g+2)*(2*g-1) := by
      have hsub : 2*g-1+1 = 2*g := by omega
      nlinarith
    exact Nat.coprime_iff_gcd_eq_one.mpr ((congruent_add haux).gcd_eq.trans (Nat.gcd_one_left _))
  obtain ⟨p, hgt, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (by positivity) ((c0.mul_right c2).mul_right c1)
  have hs := hpa.add_right 1
  rw [ha] at hs
  refine ⟨p, hgt, hp, ?_, ?_⟩
  · have hmod : p+1 ≡ g [MOD g+1] :=
      (hs.of_dvd (dvd_mul_left _ _)).trans (congruent_add (t := 2*g) (by ring))
    apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  · have hm : p+1 ≡ g*(2*g+3) [MOD g*(g+2)] := hs.of_dvd (dvd_mul_right _ _)
    have ht : (2*g+3).Coprime (g+2) :=
      cop_complement (t := 2) (b := 1) (by ring) (Nat.coprime_one_left _)
    rw [hm.gcd_eq, Nat.gcd_mul_left, ht.gcd_eq_one, mul_one]

/-- Every positive even target occurs on p*q^2 with B < p < q prime. -/
theorem even_seed (g B : ℕ) (hg : 0 < g) (he : Even g) :
    ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ value (p * q ^ 2) = g := by
  obtain ⟨p, hgt, hp, hc, hd⟩ := seed_prime g B hg he
  obtain ⟨q, hqgt, hq, hqr⟩ :=
    Nat.forall_exists_prime_gt_and_modEq p (by positivity) hc
  have heq : q ^ 2 - 1 ≡ g * (g+2) [MOD p+1] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (one_le_pow₀ hq.one_le), show g*(g+2)+1 = (g+1)^2 by ring]
    exact hqr.pow 2
  refine ⟨p, q, hgt, hqgt, hp, hq, ?_⟩
  rw [prime_square_update hp.pos hq, prime_value hp, Nat.gcd_comm, heq.gcd_eq,
    Nat.gcd_comm, hd]

private theorem count_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).primeFactors.card = 1 := by
  rw [Nat.primeFactors_pow _ hk.ne', hp.primeFactors, Finset.card_singleton]

private theorem count_step {m q : ℕ} (hm : 0 < m) (h : m < q) (hq : q.Prime) :
    (m * q ^ 2).primeFactors.card = m.primeFactors.card + 1 := by
  have hn : q ∉ m.primeFactors := fun a =>
    (not_le_of_gt h) (Nat.le_of_dvd hm (Nat.mem_primeFactors.mp a).2.1)
  rw [Nat.primeFactors_mul hm.ne' (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_pow _ (by decide : 2 ≠ 0), hq.primeFactors, Finset.union_comm,
    Finset.singleton_union, Finset.card_insert_of_notMem hn]

/-- Appending one new prime square preserves any positive value. -/
theorem extend {g m : ℕ} (hm : 1 < m) (hg : 0 < g) (hv : value m = g) (B : ℕ) :
    ∃ n : ℕ, 1 < n ∧ ¬n.Prime ∧ B < n ∧ m ∣ n ∧
      n.primeFactors.card = m.primeFactors.card + 1 ∧ value n = g := by
  obtain ⟨q, hb, hq, h1⟩ := Nat.forall_exists_prime_gt_and_modEq (max B m)
    hg.ne' (Nat.coprime_one_left _)
  have hmq : m < q := lt_of_le_of_lt (le_max_right _ _) hb
  have hq2 : q < q^2 := by nlinarith
  have hn : q ^ 2 ≤ m * q ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hB := lt_of_le_of_lt (le_max_left _ _) hb
  refine ⟨m*q^2, by omega, Nat.not_prime_mul (by omega) (by omega), by omega,
    dvd_mul_right _ _, count_step (by omega) hmq hq, ?_⟩
  have h2 : q ^ 2 ≡ 1 [MOD g] := by simpa only [one_pow] using h1.pow 2
  have hd := (Nat.modEq_iff_dvd' (show 1 ≤ q ^ 2 by omega)).mp h2.symm
  rw [prime_square_update (by omega) hq, hv, Nat.gcd_eq_left hd]

/-- The range restricted to composites with exactly r+2 distinct prime factors.
    Such realizations can exceed any prescribed bound B. -/
theorem prescribed (g r B : ℕ) (hg : 0 < g) :
    (∃ m : ℕ, 1 < m ∧ ¬m.Prime ∧ B < m ∧ m.primeFactors.card = r+2 ∧ value m = g) ↔
      Even g ∨ g = 1 ∨ g = 3 := by
  constructor
  · rintro ⟨m, hm, _, _, _, rfl⟩
    exact range_bound (by omega)
  · intro ha
    induction r with
    | zero =>
      rcases ha with he | rfl | rfl
      · obtain ⟨p, q, hb, h, hp, hq, hv⟩ := even_seed g B hg he
        have hp1 := hp.one_lt
        have hq2 : q < q^2 := by nlinarith
        have ht : q^2 ≤ p * q^2 := Nat.le_mul_of_pos_left _ hp.pos
        refine ⟨p*q^2, by omega, Nat.not_prime_mul hp.ne_one (by omega),
          by omega, ?_, hv⟩
        rw [count_step hp.pos h hq, hp.primeFactors, Finset.card_singleton]
      · obtain ⟨n, hn, hnp, hb, _, hc, hv⟩ :=
          extend (m := 4) (g := 1) (by decide) hg (by decide) B
        exact ⟨n, hn, hnp, hb, hc.trans
          (congrArg (· + 1) (count_pow (k := 2) Nat.prime_two (by decide))), hv⟩
      · obtain ⟨n, hn, hnp, hb, _, hc, hv⟩ :=
          extend (m := 8) (g := 3) (by decide) hg (by decide) B
        exact ⟨n, hn, hnp, hb, hc.trans
          (congrArg (· + 1) (count_pow (k := 3) Nat.prime_two (by decide))), hv⟩
    | succ r ih =>
      obtain ⟨m, hm, _, _, hc, hv⟩ := ih
      obtain ⟨n, hn, hnp, hb, _, hcn, hvn⟩ := extend hm hg hv B
      exact ⟨n, hn, hnp, hb, by omega, hvn⟩

/-- The remaining case of exactly one distinct prime divisor. -/
theorem one_factor (g : ℕ) :
    (∃ m : ℕ, 1 < m ∧ ¬m.Prime ∧ m.primeFactors.card = 1 ∧ value m = g) ↔
      g = 1 ∨ g = 2 ∨ ∃ p : ℕ, p.Prime ∧ g = p+1 := by
  constructor
  · rintro ⟨m, _, _, hc, rfl⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp
      (isPrimePow_iff_card_primeFactors_eq_one.mpr hc)
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [even_power p t hp.pos (by omega)]
      exact ((Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right _ _)).imp_right Or.inl
    · rw [odd_power p t hp.pos, prime_value hp]
      exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  · rintro (rfl | rfl | ⟨p, hp, rfl⟩)
    · exact ⟨4, by decide, by decide, count_pow (k := 2) Nat.prime_two (by decide), by decide⟩
    · exact ⟨9, by decide, by decide, count_pow (k := 2) Nat.prime_three (by decide), by decide⟩
    · have h := hp.one_lt
      refine ⟨p ^ 3, one_lt_pow₀ h (by decide), ?_, ?_, ?_⟩
      · rw [pow_succ]
        exact Nat.not_prime_mul (ne_of_gt (one_lt_pow₀ h (by decide))) hp.ne_one
      · rw [Nat.primeFactors_pow p (by decide : 3 ≠ 0), hp.primeFactors, Finset.card_singleton]
      · exact (odd_power p 1 hp.pos).trans (prime_value hp)

/-- One distinct prime divisor also admits witnesses above any bound
    whenever the value is possible at all. -/
theorem one_factor_beyond (g B : ℕ) :
    (∃ m : ℕ, 1 < m ∧ ¬m.Prime ∧ B < m ∧ m.primeFactors.card = 1 ∧ value m = g) ↔
      g = 1 ∨ g = 2 ∨ ∃ p : ℕ, p.Prime ∧ g = p+1 := by
  rw [← one_factor g]
  constructor
  · rintro ⟨m, h, hn, _, hc, hv⟩
    exact ⟨m, h, hn, hc, hv⟩
  · rintro ⟨m, h, _, hc, hv⟩
    let e := 2*(B+1)+1
    have he : 2 ≤ e := by unfold e; omega
    have ht : e < m ^ e := Nat.lt_pow_self h
    have hb : B < e := by unfold e; omega
    refine ⟨m^e, by omega, Nat.Prime.not_prime_pow he, by omega, ?_, ?_⟩
    · rwa [Nat.primeFactors_pow m (by omega : e ≠ 0)]
    · exact (odd_power m (B+1) (by omega)).trans hv

end A143772

theorem OMA.solution : type_of% @OMA.S_oeis_a143772.main := by
  intro g hg
  constructor
  · rintro ⟨m, hm, _, rfl⟩
    exact A143772.range_bound (by omega)
  · intro h
    obtain ⟨m, hm, hnp, _, _, hv⟩ := (A143772.prescribed g 0 0 hg).mpr h
    exact ⟨m, hm, hnp, hv⟩
