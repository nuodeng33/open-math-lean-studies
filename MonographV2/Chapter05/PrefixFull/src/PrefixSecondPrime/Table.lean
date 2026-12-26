import PrefixSecondPrime.Witness6
import PrefixSecondPrime.Witness7
import PrefixSecondPrime.Witness8
import PrefixSecondPrime.Witness9
import PrefixSecondPrime.Witness10
import PrefixSecondPrime.Witness11

namespace MF25.PrefixFreedom.SecondPrime

theorem ranks_mod_257 :
    PrimeRanks Witness6.output 9 33 24 ∧ PrimeRanks Witness7.output 9 45 36 ∧
    PrimeRanks Witness8.output 5 57 52 ∧ PrimeRanks Witness9.output 6 73 67 ∧
    PrimeRanks Witness10.output 6 89 83 ∧ PrimeRanks Witness11.output 6 109 103 :=
  ⟨Witness6.ranks,Witness7.ranks,Witness8.ranks,Witness9.ranks,Witness10.ranks,Witness11.ranks⟩

#print axioms ranks_mod_257
end MF25.PrefixFreedom.SecondPrime
