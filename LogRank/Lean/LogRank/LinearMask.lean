module

public import LogRank.LocalMaskCriterion

/-! Linear witnesses from projections. Their dimension need only
pay for a spanning set of the column space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def linearWord (a : Z → ℝ) (w : words Z 2) : ℝ :=
  if h : w.1.val = 0 then 1 else a (w.2 ⟨0,Nat.pos_of_ne_zero h⟩)

theorem word_norm (a : Z → ℝ) :
    linearWord a ⬝ᵥ linearWord a = 1 + a ⬝ᵥ a := by
  rw [dotProduct,Fintype.sum_sigma,Fin.sum_univ_two]
  change (∑ _ : Fin 0 → Z, (1:ℝ)*1) +
    (∑ v : Fin 1 → Z, a (v 0)*a (v 0)) = _
  rw [Fintype.sum_unique,one_mul,dotProduct]
  exact congrArg (1 + ·) (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Z) _ _ fun _ => rfl)

omit [Fintype X] in
theorem word_read (a : Z → ℝ) (z : X → Z → ℝ) (x i) :
    (features z 1 x 2 *ᵥ linearWord a) i = 1 + (z i ⬝ᵥ a - z x ⬝ᵥ a) := by
  rw [mulVec,dotProduct,Fintype.sum_sigma,Fin.sum_univ_two]
  have he : (∑ v : Fin 1 → Z, (z i (v 0)-z x (v 0))*a (v 0)) =
      z i ⬝ᵥ a - z x ⬝ᵥ a := by
    rw [← sub_dotProduct]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Z) _ _ fun _ => rfl
  simpa [features,linearWord] using he

variable {f : X → Y → Bool} {x : X} {y : Y} {u : ℕ}

omit [Fintype X] [Fintype Y] in
theorem cheap_linear (a : Z → ℝ) (ha : a ⬝ᵥ a ≤ u) (hx : z x ⬝ᵥ a = 1)
    (hh : ∀ i, f i y ≠ f x y → z i ⬝ᵥ a = 0) :
    Cheap u f z x y := by
  refine ⟨2,linearWord a,?_,?_,fun i h => ?_⟩
  · rw [word_norm]; exact add_le_add_right ha _
  · rw [word_read,sub_self,add_zero]
  rw [word_read,hh _ h,hx]
  norm_num

end LogRank.Angle
