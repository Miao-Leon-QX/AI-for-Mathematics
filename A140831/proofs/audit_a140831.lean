/-!
Append this audit to `oeis-a140831.lean` before running Lean. The verifier first
submits the unmodified source to the project checker.
-/

namespace A140831ArchiveAudit

open OMA.S_oeis_a140831 (inversion)

example (offsets : Finset ℕ) :
    ∃ modulus residue : ℕ, 0 < modulus ∧
      ∀ n : ℕ, 0 < n → n ≡ residue [MOD modulus] →
        ∀ i ∈ offsets, inversion (n + i) :=
  A140831Patterns.congruence_pattern offsets

example (length bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ ∀ i : ℕ, i < length → inversion (n + i) :=
  A140831Patterns.runs_beyond length bound

theorem three_consecutive :
    inversion 24636324 ∧ inversion 24636325 ∧ inversion 24636326 := by
  refine ⟨?_, ?_, ?_⟩
  · apply A140831Patterns.inversion_of_residues (p := 2) (q := 3) <;> decide
  · apply A140831Patterns.inversion_of_residues (p := 5) (q := 7) <;> decide
  · apply A140831Patterns.inversion_of_residues (p := 11) (q := 13) <;> decide

theorem spaced_pattern :
    1000000000 < (1598657196 : ℕ) ∧
      inversion (1598657196 + 0) ∧ inversion (1598657196 + 4) ∧
      inversion (1598657196 + 7) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · apply A140831Patterns.inversion_of_residues (p := 2) (q := 3) <;> decide
  · apply A140831Patterns.inversion_of_residues (p := 5) (q := 7) <;> decide
  · apply A140831Patterns.inversion_of_residues (p := 11) (q := 13) <;> decide

end A140831ArchiveAudit

#print axioms A140831Patterns.congruence_pattern
#print axioms A140831Patterns.pattern_beyond
#print axioms A140831Patterns.runs_beyond
#print axioms A140831ArchiveAudit.three_consecutive
#print axioms A140831ArchiveAudit.spaced_pattern
#print axioms OMA.solution
