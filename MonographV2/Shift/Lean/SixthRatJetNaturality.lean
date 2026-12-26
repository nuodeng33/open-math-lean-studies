import Mathlib.Algebra.Algebra.Hom
import SixthRatJetSound

namespace MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.TransferBase64
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

theorem evalMKey_naturality (φ : A →ₐ[ℚ] B) (x : ℕ → A) : ∀ n i m : ℕ,
    φ (evalMKey x n i m) = evalMKey (φ ∘ x) n i m
  | 0, _, _ => map_one _
  | n+1, i, m => by
    rw [evalMKey,evalMKey,map_mul,map_pow,evalMKey_naturality φ x n (i+1) (m/64)]
    rfl

theorem evalR_naturality (n : ℕ) (φ : A →ₐ[ℚ] B) (x : ℕ → A) : ∀ p : RP,
    φ (evalR n x p) = evalR n (φ ∘ x) p
  | [] => map_zero _
  | (m,c)::p => by
    rw [evalR,evalR,map_add,map_mul,φ.commutes,evalMKey_naturality,evalR_naturality n φ x p]

#print axioms evalMKey_naturality
#print axioms evalR_naturality
end MF25.ReflectionSixthPacket.RatJet
