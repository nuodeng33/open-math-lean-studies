import KSFullUnaryGrid

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
variable {M : Type} [AddCommGroup M]
variable {R : Type} [CommRing R] [Module R M]

def mask (n : ℕ) (x : Both M) : Both M :=
  fun i j => if n = length i j then x i j else 0

theorem vertical (n : ℕ) (x : Both M) (f g : R × R) (i j : Fin 4) :
    product f g (mask n x) i j =
      if n = length i j + 1 then product f g x i j else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [mask,product,D,length,horizontal,Matrix.vecHead,Matrix.vecTail] <;>
    split_ifs <;> simp_all

theorem project {B : Type} (x : Both (B → M)) (f g : R × R) (i j : Fin 4) (b : B) :
    product f g (fun p q => x p q b) i j = product f g x i j b := by
  fin_cases i <;> fin_cases j <;> rfl

theorem selected {B : Type} (i j : Fin 4) (H : B → M) (b : B) :
    signed i j H b = signed i j (H b) := by
  unfold signed
  split <;> rfl

end
end KSUnary