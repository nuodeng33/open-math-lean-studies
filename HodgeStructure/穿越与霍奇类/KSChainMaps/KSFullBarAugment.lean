import KSFullBarSquare

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

def augmentation : Group M →+ M :=
  extend (fun n _ => if n=0 then AddMonoidHom.id _ else 0)

theorem augment (n : ℕ) (w : Word) (x : M) :
    augmentation (atom n w x) = if n=0 then x else 0 := by
  rw [augmentation,applied _ (fun _ _ _ _ => rfl)]
  split <;> rfl

theorem erase : augmentation.comp (boundary (M:=M)) = 0 := by
  apply determine
  intro n w x
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.zero_apply]
  rcases n with _ | _ | n
  · rw [boundaryZero,map_zero]
  · rw [boundarySucc,map_sum]
    simp [map_zsmul,augment,Finset.sum_range_succ,KSDg.neg]
  rw [boundarySucc,map_sum]
  simp [map_zsmul,augment]

def unit : M →+ Group M := atom 0 0

theorem round (x : M) : augmentation (unit x) = x := augment 0 0 x

def head (w : Word) : Word
  | 0 => 0
  | i+1 => w i

def contract : Group M →+ Group M :=
  extend (fun n w => atom (n+1) (head w))

theorem contractAt (n : ℕ) (w : Word) (x : M) :
    contract (atom n w x) = atom (n+1) (head w) x := by
  apply applied (fun k t => atom (k+1) (head t)) _ n w x
  intro k s t h
  apply respects
  intro i p
  cases i
  · rfl
  exact h _ (by omega)

end
end KSBar