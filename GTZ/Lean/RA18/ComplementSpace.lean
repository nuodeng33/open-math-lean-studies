module

public import RA18.SparseStrict
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Orthogonality for positive weights below one. In coordinates
with factors √(1-w) and √w, complementary rows exchange the two
energies of the selection test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

def headPart (w u : ι → ℝ) (i : ι) := Real.sqrt (1 - w i)*u i
def tailPart (w u : ι → ℝ) (i : ι) := Real.sqrt (w i)*u i

def Paired (A : Matrix ι (Fin r) ℝ) (B : Matrix ι (Fin s) ℝ) (w : ι → ℝ) : Prop :=
  ∀ x y, ∑ i, headPart w (A *ᵥ x) i * tailPart w (B *ᵥ y) i = 0

theorem Paired.flip (hh : Paired A B w) : Paired B A w := by
  intro y x
  refine Eq.trans ?_ (hh x y)
  refine sum_congr rfl fun i _ => ?_
  unfold headPart tailPart
  ring

theorem paired_exists (hi : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (ht : ∀ i, w i < 1) (hc : r+s=Fintype.card ι) :
    ∃ B : Matrix ι (Fin s) ℝ, Function.Injective B.mulVec ∧ Paired A B w := by
  classical
  let d := fun i => Real.sqrt (1-w i) * Real.sqrt (w i)
  let D := diagonal d * A
  have hd (i) : 0 < d i :=
    mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr (ht i))) (Real.sqrt_pos.mpr (hw i))
  have hj : Function.Injective D.mulVecLin := by
    intro x y h
    apply hi
    funext i
    simpa only [D,mulVecLin_apply,← mulVec_mulVec,mulVec_diagonal,
      mul_right_inj' (hd i).ne'] using congrFun h i
  let L := Dᵀ.mulVecLin
  have he : Module.finrank ℝ (Fin s → ℝ) = Module.finrank ℝ (LinearMap.ker L) := by
    have hp := L.finrank_range_add_finrank_ker
    unfold L at *
    rw [finrank_range_mulVecLin,Matrix.rank_transpose,← finrank_range_mulVecLin,
      LinearMap.finrank_range_of_inj hj,Module.finrank_pi,Fintype.card_fin,Module.finrank_pi] at hp
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq (Fin s → ℝ) (LinearMap.ker L) he
  let f := (LinearMap.ker L).subtype.comp e.toLinearMap
  refine ⟨LinearMap.toMatrix' f,?_,?_⟩
  · intro x y h
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at h
    exact e.injective (Subtype.ext h)
  intro x y
  rw [LinearMap.toMatrix'_mulVec]
  have hz : Dᵀ *ᵥ f y = 0 := (e y).property
  have hx : (f y) ⬝ᵥ (D *ᵥ x) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,hz,zero_dotProduct]
  refine Eq.trans ?_ hx
  rw [dotProduct]
  refine sum_congr rfl fun i _ => ?_
  unfold D headPart tailPart
  rw [← mulVec_mulVec,mulVec_diagonal]
  unfold d
  ring

end RA18.Weight
