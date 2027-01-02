module

public import LogRank.IrisPhysical

/-! One fixed real linear map produces both rotated families of first marks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}

def slotMap (g : Coef Z d) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ) :
    Coef Z d →ₗ[ℝ] FieldOf (Axis Z d) where
  toFun := slot g r U V w v
  map_add' a b := by
    simp only [slot,moved_show,lin,Pi.add_apply,add_smul,Finset.sum_add_distrib,showAt_add]
  map_smul' c a := by
    simp only [slot,moved_show,lin,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      ← smul_smul,← smul_sum]
    exact showAt_smul ..

def site (g : Coef Z d) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ)
    (i : Axis Z d) : FieldOf (Axis Z d) :=
  moved d (pair₁ g) r (letters U V) (product U V) w v (letters U V i)

theorem slot_inl (g : Coef Z d) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ)
    (i : Key Z d) :
    slot g r U V w v (U.col i) = site g r U V w v (.inl i) := by
  rw [slot,lin_letterWord]
  rfl

theorem slot_inr (g : Coef Z d) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ)
    (i : Key Z d) :
    slot g r U V w v (V.col i) = site g r U V w v (.inr i) := by
  rw [slot,lin_letterWord]
  rfl

theorem slot_columns (g : Coef Z d) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ)
    (A : Op Z d) (x : Coef Z d) :
    slot g r U V w v (A *ᵥ x) = ∑ i, x i • slot g r U V w v (A.col i) := by
  have he : A *ᵥ x = ∑ i, x i • A.col i := by
    funext a
    simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact (map_sum (slotMap g r U V w v) _ _).trans
    (sum_congr rfl fun i _ => map_smul (slotMap g r U V w v) _ _)

theorem slot_resolve (F : Op Z d) (x y : Coef Z d) (hy : F *ᵥ x = V *ᵥ y) :
    slot g r U V w v x =
      slot g r U V w v (x - F *ᵥ x) + ∑ i, y i • site g r U V w v (.inr i) := by
  have h : slot g r U V w v (x - F *ᵥ x) =
      slot g r U V w v x - slot g r U V w v (F *ᵥ x) := map_sub (slotMap ..) _ _
  rw [h,hy,slot_columns]
  simp only [slot_inr,sub_add_cancel]

end LogRank.Iris
