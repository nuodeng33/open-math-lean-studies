import SixthRatJetSound

namespace MF25.ReflectionSixthPacket.RatJet

abbrev SparseDigits := List (ℕ × ℕ)
abbrev SparseRatRows := List (SparseDigits × ℚ)

def sparseEval {A : Type*} [CommRing A] (x : ℕ → A) : SparseDigits → A
  | [] => 1
  | (j,d)::p => x j ^ d * sparseEval x p

def evalSparseRows {A : Type*} [CommRing A] [Algebra ℚ A] (x : ℕ → A) : SparseRatRows → A
  | [] => 0
  | (m,c)::p => algebraMap ℚ A c * sparseEval x m + evalSparseRows x p

#print axioms sparseEval
#print axioms evalSparseRows
end MF25.ReflectionSixthPacket.RatJet
