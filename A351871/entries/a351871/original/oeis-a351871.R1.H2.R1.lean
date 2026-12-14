import OMAReductions.R_oeis_a351871_R1
import Mathlib

/-!
# Coprime starting pairs for bounded returns in OEIS A351871

If an orbit never meets a coprime pair, any odd upper bound for its
initial terms bounds the entire orbit. An orbit with finitely many coprime
pairs therefore has a bounded tail. Otherwise, move the initial index to a
coprime pair and use parity to obtain one of two ordered cases.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1

open OMA.S_oeis_a351871 (st term)

private theorem step_pos {a b : ℕ} (ha : 0 < a) : 0 < a.gcd b + (a + b) / a.gcd b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  exact Nat.lt_of_lt_of_le hg (Nat.le_add_right _ _)

private theorem state_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    0 < (st x y n).1 ∧ 0 < (st x y n).2 := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih => exact ⟨ih.2, step_pos ih.1⟩

private theorem state_tail (x y k n : ℕ) :
    st (st x y k).1 (st x y k).2 n = st x y (k + n) := by
  induction n with
  | zero => cases st x y k; rfl
  | succ n ih =>
    change st (st x y k).1 (st x y k).2 (n + 1) = st x y ((k + n) + 1)
    simp only [st, ih]

private theorem next_even_of_different_parity {a b : ℕ}
    (h : a % 2 ≠ b % 2) : (a.gcd b + (a + b) / a.gcd b) % 2 = 0 := by
  let g := a.gcd b
  let q := (a + b) / g
  have hsum : (a + b) % 2 = 1 := by omega
  have hprod : q * g = a + b :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  have hp : ((q % 2) * (g % 2)) % 2 = 1 := by
    rw [← Nat.mul_mod, hprod, hsum]
  have hg : g % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one g with hz | ho
    · simp [hz] at hp
    · exact ho
  have hq : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with hz | ho
    · simp [hz] at hp
    · exact ho
  change (g + q) % 2 = 0
  omega

private theorem state_has_even {x y : ℕ} (h : x % 2 = 0 ∨ y % 2 = 0) (n : ℕ) :
    (st x y n).1 % 2 = 0 ∨ (st x y n).2 % 2 = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    by_cases hb : (st x y n).2 % 2 = 0
    · exact Or.inl hb
    · have ha := ih.resolve_right hb
      exact Or.inr (next_even_of_different_parity (by omega))

private theorem gcd_add_one (a : ℕ) : a.gcd (a + 1) = 1 := by
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right a (a + 1)) (Nat.gcd_dvd_left a (a + 1))
  rwa [Nat.add_sub_cancel_left, Nat.dvd_one] at hd

private theorem equal_pair_hits_coprime {x y k : ℕ}
    (hpos : 0 < (st x y k).1) (h : (st x y k).1 = (st x y k).2) :
    ∃ n, (st x y n).1.gcd (st x y n).2 = 1 := by
  set a := (st x y k).1 with ha
  have hs : st x y k = (a, a) := by
    apply Prod.ext
    · rfl
    · exact h.symm
  have first : st x y (k + 1) = (a, a + 2) := by
    rw [st, hs]
    change (a, a.gcd a + (a + a) / a.gcd a) = (a, a + 2)
    simp only [Nat.gcd_self]
    rw [← Nat.mul_two, Nat.mul_div_cancel_left 2 hpos]
  let g := a.gcd (a + 2)
  have hgdiv : g ∣ 2 := by
    have hd := Nat.dvd_sub (Nat.gcd_dvd_right a (a + 2)) (Nat.gcd_dvd_left a (a + 2))
    rwa [Nat.add_sub_cancel_left] at hd
  by_cases hg : g = 1
  · exact ⟨k + 1, by simpa only [first] using hg⟩
  · have hg2 : g = 2 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hgdiv
      have hpos : 0 < g := by
        by_contra! hle'
        have : g = 0 := by omega
        simp [this] at hgdiv
      omega
    have second : st x y (k + 2) = (a + 2, a + 3) := by
      change st x y ((k + 1) + 1) = _
      rw [st, first]
      change (a + 2, g + (a + (a + 2)) / g) = _
      rw [hg2]
      congr 1
      omega
    refine ⟨k + 2, ?_⟩
    rw [second]
    exact gcd_add_one (a + 2)

private theorem next_le_odd_bound_of_ordered {a b B : ℕ}
    (ha : 0 < a) (hab : a < b) (hg : 2 ≤ a.gcd b) (hb : b ≤ B) (hB : B % 2 = 1) :
    a.gcd b + (a + b) / a.gcd b ≤ B := by
  let g := a.gcd b
  let z := g + (a + b) / g
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hpos : 0 < g := by change 0 < a.gcd b; omega
  change 2 ≤ g at hg
  have hgd : g ∣ b - a := Nat.dvd_sub hgb hga
  have hd := Nat.le_of_dvd (by omega : 0 < b - a) hgd
  have hagb : a + g ≤ b := by omega
  have back : z * g = g * g + (a + b) := by
    change (g + (a + b) / g) * g = g * g + (a + b)
    rw [Nat.add_mul, Nat.div_mul_cancel (Nat.dvd_add hga hgb)]
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show g ≤ b by omega)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hagb
  have equation : (b + 1) * g = z * g + u * v + w := by
    apply Nat.add_right_cancel (m := g)
    calc
      (b + 1) * g + g = g * g + 2 * b + u * v := by rw [hv, hu]; ring
      _ = z * g + u * v + w + g := by
        rw [back, show 2 * b = b + (a + g + w) by omega]
        ring
  have hz : z ≤ b + 1 := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h hpos
    omega
  change z ≤ B
  by_cases hlt : b < B
  · omega
  · have hbB : b = B := by omega
    have hg2 : g ≠ 2 := by
      intro he
      have hdiv : 2 ∣ b := he ▸ hgb
      obtain ⟨t, ht⟩ := hdiv
      omega
    have hup : 0 < u := by omega
    have hvp : 0 < v := by omega
    have huv : 0 < u * v := Nat.mul_pos hup hvp
    have hzm : z * g < (b + 1) * g := by omega
    by_contra! h
    have := Nat.mul_le_mul_right g (show b + 1 ≤ z by omega)
    omega

private theorem next_le_odd_bound {a b B : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (hg : 2 ≤ a.gcd b) (haB : a ≤ B) (hbB : b ≤ B) (hB : B % 2 = 1) :
    a.gcd b + (a + b) / a.gcd b ≤ B := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact next_le_odd_bound_of_ordered ha hlt hg hbB hB
  · simp only [Nat.gcd_comm a b, Nat.add_comm a b] at hg ⊢
    exact next_le_odd_bound_of_ordered hb hgt hg haB hB

/-- An odd upper bound propagates along an orbit that avoids coprime pairs. -/
theorem bounded_without_coprime_pair {x y B : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxB : x ≤ B) (hyB : y ≤ B) (hB : B % 2 = 1)
    (hc : ∀ n, ¬ Nat.Coprime (st x y n).1 (st x y n).2) : ∀ n, term x y n ≤ B := by
  have bound (n : ℕ) : (st x y n).1 ≤ B ∧ (st x y n).2 ≤ B := by
    induction n with
    | zero => exact ⟨hxB, hyB⟩
    | succ n ih =>
      obtain ⟨hp, hq⟩ := state_pos hx hy n
      have hne : (st x y n).1 ≠ (st x y n).2 := by
        intro h
        obtain ⟨k, hk⟩ := equal_pair_hits_coprime hp h
        exact hc k hk
      have hgp := Nat.gcd_pos_of_pos_left (st x y n).2 hp
      have hg1 : (st x y n).1.gcd (st x y n).2 ≠ 1 := hc n
      have hg : 2 ≤ (st x y n).1.gcd (st x y n).2 := by omega
      exact ⟨ih.2, next_le_odd_bound hp hq hne hg ih.1 ih.2 hB⟩
  exact fun n => (bound n).1

/-- Bounded returns from a coprime odd-even pair, for which there are coprime pairs at arbitrarily late indices. -/
def H1 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Odd x → Even y → x.Coprime y →
  (∀ N, ∃ n ≥ N, Nat.Coprime (st x y n).1 (st x y n).2) →
  ∃ B : ℕ, ∀ N, ∃ n ≥ N, term x y n ≤ B

/-- Bounded returns from a coprime even-odd pair, for which there are coprime pairs at arbitrarily late indices. -/
def H2 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Even x → Odd y → x.Coprime y →
  (∀ N, ∃ n ≥ N, Nat.Coprime (st x y n).1 (st x y n).2) →
  ∃ B : ℕ, ∀ N, ∃ n ≥ N, term x y n ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1.H2 := by
  intro h₁ h₂ x y hx hy hxy
  have even_start : x % 2 = 0 ∨ y % 2 = 0 := by
    simp only [Nat.odd_iff] at hxy
    omega
  by_cases hit : ∀ N : ℕ, ∃ n ≥ N, Nat.Coprime (st x y n).1 (st x y n).2
  · obtain ⟨k, _, hk⟩ := hit 0
    let a := (st x y k).1
    let b := (st x y k).2
    change a.gcd b = 1 at hk
    obtain ⟨ha, hb⟩ := state_pos hx hy k
    change 0 < a at ha
    change 0 < b at hb
    have he := state_has_even even_start k
    change a % 2 = 0 ∨ b % 2 = 0 at he
    have not_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
      rintro ⟨hea, heb⟩
      have hd : 2 ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hea) (Nat.dvd_of_mod_eq_zero heb)
      rw [hk] at hd
      norm_num at hd
    have still_coprime (N : ℕ) : ∃ n ≥ N, Nat.Coprime (st a b n).1 (st a b n).2 := by
      obtain ⟨m, hm, hcoprime⟩ := hit (k + N)
      refine ⟨m - k, by omega, ?_⟩
      have hs : st a b (m - k) = st x y m := calc
        st a b (m - k) = st x y (k + (m - k)) := state_tail x y k (m - k)
        _ = st x y m := congrArg (st x y) (by omega)
      rw [hs]
      exact hcoprime
    have visits : ∃ B : ℕ, ∀ N, ∃ n ≥ N, term a b n ≤ B := by
      rcases he with ea | eb
      · exact h₂ a b ha hb (Nat.even_iff.mpr ea) (Nat.odd_iff.mpr (by omega)) hk still_coprime
      · exact h₁ a b ha hb (Nat.odd_iff.mpr (by omega)) (Nat.even_iff.mpr eb) hk still_coprime
    obtain ⟨B, hv⟩ := visits
    refine ⟨B, fun N => ?_⟩
    obtain ⟨n, hN, hn⟩ := hv N
    refine ⟨k + n, by omega, ?_⟩
    have ht : term a b n = term x y (k + n) :=
      congrArg Prod.fst (state_tail x y k n)
    exact ht ▸ hn
  · push Not at hit
    obtain ⟨k, hk⟩ := hit
    let a := (st x y k).1
    let b := (st x y k).2
    let B := 2 * (a + b) + 1
    obtain ⟨ha, hb⟩ := state_pos hx hy k
    have hB : B % 2 = 1 := by dsimp [B]; omega
    have hab : a ≤ B ∧ b ≤ B := by dsimp [B]; omega
    have tail_without_coprime (n : ℕ) : ¬ Nat.Coprime (st a b n).1 (st a b n).2 := by
      rw [show st a b n = st x y (k + n) from state_tail x y k n]
      exact hk (k + n) (by omega)
    refine ⟨B, fun N => ⟨k + N, by omega, ?_⟩⟩
    have hbound := bounded_without_coprime_pair ha hb hab.1 hab.2 hB tail_without_coprime N
    have ht : term a b N = term x y (k + N) := congrArg Prod.fst (state_tail x y k N)
    exact ht ▸ hbound

end OMA.R_oeis_a351871_R1_H2_R1
