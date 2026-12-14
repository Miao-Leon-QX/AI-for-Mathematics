import OMAStatements.S_oeis_a140831
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Prime-power inversions at finitely many prescribed offsets

Credit: Qixin Miao (ORCID 0009-0003-8664-632X), with Codex assistance.
-/

namespace A140831Patterns

open OMA.S_oeis_a140831 (inversion)

private theorem coprime_of_lt_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hlt : m < p) : m.Coprime p :=
  ((hp.coprime_iff_not_dvd).2 fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hm h)).symm

private theorem fresh_prime_pair (m : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m < p ∧ p < q ∧ q < p ^ 2 := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max (m + 1) 3)
  obtain ⟨q, hq, hpq, hq_bound⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hbound
  have hpm : m < p := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hbound)
  have hp_sq : 2 * p < p ^ 2 := by
    have h := Nat.mul_le_mul_right p hp3
    nlinarith
  exact ⟨p, q, hp, hq, hpm, hpq, hq_bound.trans_lt hp_sq⟩

/-- The two prime-square residues certify an inversion in the prime-power factors. -/
private theorem inversion_of_residues {n p q : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) (hsmall : q < p ^ 2)
    (hpr : n ≡ 0 [MOD p ^ 2]) (hqr : n ≡ q [MOD q ^ 2]) : inversion n := by
  have hp2 : p ^ 2 ∣ n := Nat.modEq_zero_iff_dvd.1 hpr
  have hq_mod : n ≡ q [MOD q] := hqr.of_dvd (dvd_pow_self q two_ne_zero)
  have hqd : q ∣ n := Nat.modEq_zero_iff_dvd.1 (hq_mod.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  have hq_nsq : ¬ q ^ 2 ∣ n := by
    intro h
    have hq_sq_dvd : q ^ 2 ∣ q := Nat.modEq_zero_iff_dvd.1
      (hqr.symm.trans (Nat.modEq_zero_iff_dvd.2 h))
    have hq2 := Nat.mul_le_mul_right q hq.two_le
    have hq_sq_gt : q < q ^ 2 := by nlinarith [hq.pos]
    exact (not_le_of_gt hq_sq_gt) (Nat.le_of_dvd hq.pos hq_sq_dvd)
  have hp_exp := (hp.pow_dvd_iff_le_factorization hn.ne').1 hp2
  have hq_exp : n.factorization q = 1 := by
    have hge := (hq.dvd_iff_one_le_factorization hn.ne').1 hqd
    have hlt : ¬ 2 ≤ n.factorization q := fun h =>
      hq_nsq ((hq.pow_dvd_iff_le_factorization hn.ne').2 h)
    omega
  refine ⟨hn, p, q, hp, hq, hpq, (dvd_pow_self p two_ne_zero).trans hp2, hqd, ?_⟩
  rw [hq_exp, pow_one]
  exact hsmall.trans_le (pow_le_pow_right' hp.one_le hp_exp)

/-- A natural representative of the residue obtained by subtracting an offset. -/
private theorem translated_residue {m : ℕ} (hm : 0 < m) (offset residue : ℕ) :
    ∃ r : ℕ, r + offset ≡ residue [MOD m] := by
  have hmul : offset ≤ m * offset := by
    simpa only [one_mul] using Nat.mul_le_mul_right offset (show 1 ≤ m by omega)
  have hle : offset ≤ residue + m * offset := by omega
  refine ⟨residue + m * offset - offset, ?_⟩
  rw [Nat.sub_add_cancel hle]
  have hz : m * offset ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.2 (Nat.dvd_mul_right m offset)
  simpa only [Nat.add_zero] using hz.add_left residue

/-- One residue class realizes prime-power inversions at a prescribed finite set of offsets. -/
theorem congruence_pattern (offsets : Finset ℕ) :
    ∃ modulus residue : ℕ, 0 < modulus ∧
      ∀ n : ℕ, 0 < n → n ≡ residue [MOD modulus] →
        ∀ offset ∈ offsets, inversion (n + offset) := by
  induction offsets using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, by decide, ?_⟩
    simp
  | @insert offset offsets _ ih =>
    obtain ⟨m, a, hm, hprevious⟩ := ih
    obtain ⟨p, q, hp, hq, hmp, hpq, hsmall⟩ := fresh_prime_pair m
    have hpair : (p ^ 2).Coprime (q ^ 2) :=
      (coprime_of_lt_prime hp.pos hq hpq).pow 2 2
    let block := p ^ 2 * q ^ 2
    have hb : 0 < block := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    have hcop : m.Coprime block :=
      ((coprime_of_lt_prime hm hp hmp).pow_right 2).mul_right
        ((coprime_of_lt_prime hm hq (hmp.trans hpq)).pow_right 2)
    obtain ⟨c, hp0, hqq⟩ := Nat.chineseRemainder hpair 0 q
    obtain ⟨r, hr⟩ := translated_residue hb offset c
    obtain ⟨b, hbm, hbr⟩ := Nat.chineseRemainder hcop a r
    refine ⟨m * block, b, Nat.mul_pos hm hb, ?_⟩
    intro n hn hnb j hj
    rcases Finset.mem_insert.mp hj with hj_new | hj_old
    · subst j
      have hnr : n ≡ r [MOD block] :=
        (hnb.of_dvd (Nat.dvd_mul_left block m)).trans hbr
      have hnc : n + offset ≡ c [MOD block] := (hnr.add_right offset).trans hr
      exact inversion_of_residues (by omega) hp hq hpq hsmall
        ((hnc.of_dvd (Nat.dvd_mul_right (p ^ 2) (q ^ 2))).trans hp0)
        ((hnc.of_dvd (Nat.dvd_mul_left (q ^ 2) (p ^ 2))).trans hqq)
    · exact hprevious n hn ((hnb.of_dvd (Nat.dvd_mul_right m block)).trans hbm) j hj_old

/-- Any finite set of offsets can be placed beyond any prescribed lower bound. -/
theorem pattern_beyond (offsets : Finset ℕ) (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ ∀ i ∈ offsets, inversion (n + i) := by
  obtain ⟨m, r, hm, hgood⟩ := congruence_pattern offsets
  have hmul : bound + 1 ≤ m * (bound + 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (bound + 1) (show 1 ≤ m by omega)
  have hz : m * (bound + 1) ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.2 (Nat.dvd_mul_right m (bound + 1))
  refine ⟨r + m * (bound + 1), by omega, ?_⟩
  exact hgood _ (by omega) (by simpa only [Nat.add_zero] using hz.add_left r)

/-- Runs of every length occur arbitrarily far along the natural numbers. -/
theorem runs_beyond (length bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ ∀ i : ℕ, i < length → inversion (n + i) := by
  simpa only [Finset.mem_range] using pattern_beyond (Finset.range length) bound

end A140831Patterns

theorem OMA.solution : type_of% @OMA.S_oeis_a140831.main := by
  apply Set.infinite_of_forall_exists_gt
  intro bound
  obtain ⟨n, hn, hrun⟩ := A140831Patterns.runs_beyond 2 bound
  refine ⟨n, ?_, hn⟩
  exact ⟨by simpa only [Nat.add_zero] using hrun 0 (by decide), hrun 1 (by decide)⟩
