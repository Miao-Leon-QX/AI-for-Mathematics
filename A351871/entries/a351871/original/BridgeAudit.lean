import OMAReductions.R_oeis_a351871_R1
import AIMath.A351871.OneStep

namespace AIForMath.A351871

theorem nextTerm_eq_official (m M : ℕ) :
    nextTerm m M = (OMA.S_oeis_a351871.st m M 1).2 := rfl

#print axioms nextTerm_eq_official

end AIForMath.A351871
