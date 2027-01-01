module

public import LogRank.EquinoxLayer

/-! A mean-normalized pair and the measured second moment common to its two sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

structure Aligned (f : X → Y → Bool) (U : Finset X) (T : Finset Y)
    (x : X → H → ℝ) (y : Y → H → ℝ) : Prop where
  row : U.Nonempty
  col : T.Nonempty
  left : Moment.avg U (fun i => en (x i)) = 1
  right : Moment.avg T (fun j => en (y j)) = 1
  pair : ∀ i ∈ U, ∀ j ∈ T, x i ⬝ᵥ y j = (norm f U T)⁻¹ * Paths.signed f i j

theorem Aligned.swap (h : Aligned f U T x y) :
    Aligned (fun j i => f i j) T U y x := by
  refine ⟨h.col,h.row,h.right,h.left,?_⟩
  intro j hj i hi
  rw [dotProduct_comm,h.pair _ hi _ hj,swap_norm f U T]
  rfl

theorem layer_charge (hu : U.Nonempty) (ht : T.Nonempty) (hc : 0 < c)
    (h : ∀ i ∈ U, ∀ j ∈ T, x i ⬝ᵥ y j = c * Paths.signed f i j) :
    nuclear (layer U x * (layer T y)ᵀ) = c * norm f U T := by
  rw [layer_mul h,nuclear_scale _ (div_pos hc (area_pos hu ht)),norm]
  ring

theorem Aligned.exact (h : Aligned f U T x y) (hv : V.Nonempty)
    (hw : W.Nonempty) (hi : V ⊆ U) (hj : W ⊆ T) :
    nuclear (layer V x * (layer W y)ᵀ) = norm f V W / norm f U T := by
  rw [layer_charge hv hw (inv_pos.mpr (norm_pos f h.row h.col))
    (fun i hs j ht => h.pair i (hi hs) j (hj ht)), div_eq_inv_mul]

theorem Aligned.same (h : Aligned f U T x y) {D : Matrix J H ℝ} (hD : Contractive D) :
    Moment.avg U (fun i => test D (x i)) = Moment.avg T (fun j => test D (y j)) := by
  rw [← layer_test,← layer_test]
  apply equal_grams _ _ _ hD
  rw [layer_mass,layer_mass,h.left,h.right,h.exact h.row h.col Subset.rfl Subset.rfl,
    div_self (norm_pos f h.row h.col).ne']
  norm_num

end LogRank.Equinox
