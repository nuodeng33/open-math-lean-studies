import PrefixEndpoint
import PrefixSecondPrime.Table

namespace MF25.PrefixFreedom
open SecondPrime (ModularRanks checked_ranks)

theorem ranks_mod_127 :
    ModularRanks 127 Witness6.output 9 33 24 ∧ ModularRanks 127 Witness7.output 9 45 36 ∧
    ModularRanks 127 Witness8.output 5 57 52 ∧ ModularRanks 127 Witness9.output 6 73 67 ∧
    ModularRanks 127 Witness10.output 6 89 83 ∧ ModularRanks 127 Witness11.output 6 109 103 := by
  have prime : Nat.Prime 127 := by norm_num
  exact ⟨checked_ranks prime 9 Witness6.checked_inverse,checked_ranks prime 9 Witness7.checked_inverse,
    checked_ranks prime 5 Witness8.checked_inverse,checked_ranks prime 6 Witness9.checked_inverse,
    checked_ranks prime 6 Witness10.checked_inverse,checked_ranks prime 6 Witness11.checked_inverse⟩

#print axioms ranks_mod_127
#print axioms SecondPrime.ranks_mod_257
#print axioms prefix_freedom_table
#print axioms witness_rank_table
#print axioms finite_affine_nowhere_dense
end MF25.PrefixFreedom
