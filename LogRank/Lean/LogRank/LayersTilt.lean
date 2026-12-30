module

public import LogRank.LayersProjection

/-! Under each strictly positive test the two weighted traces are exactly the two subspace dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

def multiply (w : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v := w * v
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem preserves (h : covers f V U) (w : X → ℝ) :
    covers f (V.map (multiply w)) (U.map (multiply w)) := by
  rintro _ ⟨v,hv,rfl⟩ y
  exact ⟨_,h v hv y,(mul_assoc _ _ _).symm⟩

variable [Fintype X] {p : X → ℝ}

theorem weight_map {w : X → ℝ} (hw : ∀ i, 0 < w i)
    (hp : ∀ i, p i = w i * w i)
    (P : Angle.Frame (U.map (multiply w))) :
    (∀ j, (scale (fun i => (w i)⁻¹) P.op).col j ∈ U) ∧
    ∑ i, p i * scale (fun i => (w i)⁻¹) P.op i i = (finrank ℝ U : ℝ) := by
  constructor
  · intro j
    obtain ⟨v,hv,he⟩ := P.member j
    have h : (scale (fun i => (w i)⁻¹) P.op).col j = (w j)⁻¹ • v := by
      ext i
      have hh : w i * v i = P.op i j := congrFun he i
      change (w i)⁻¹ * (w j)⁻¹ * P.op i j = (w j)⁻¹ * v i
      rw [← hh,mul_comm (w i)⁻¹,mul_assoc,inv_mul_cancel_left₀ (hw i).ne']
    rw [h]
    exact U.smul_mem _ hv
  have hi : Function.Injective (multiply w) := by
    intro v z hv
    exact funext fun i => mul_left_cancel₀ (hw i).ne' (congrFun hv i)
  rw [(Submodule.equivMapOfInjective _ hi U).finrank_eq, ← P.sum]
  apply sum_congr rfl
  intro i _
  change p i * ((w i)⁻¹ * (w i)⁻¹ * P.op i i) = P.op i i
  rw [hp, ← mul_inv, mul_inv_cancel_left₀ (mul_pos (hw i) (hw i)).ne']

theorem weighted (h : covers f V U) (hp : ∀ i, 0 < p i) :
    ∃ E O : Matrix X X ℝ, Halo.Joint f E O ∧
      (∀ j, E.col j ∈ V) ∧ (∀ j, O.col j ∈ U) ∧
      (∑ i, p i * E i i) = (finrank ℝ V : ℝ) ∧
      (∑ i, p i * O i i) = (finrank ℝ U : ℝ) := by
  let w (i : X) := √(p i)
  obtain ⟨P⟩ := Angle.frameOfSpace (V.map (multiply w))
  obtain ⟨Q⟩ := Angle.frameOfSpace (U.map (multiply w))
  have hw (i : X) : 0 < w i := sqrt_pos.mpr (hp i)
  have hw' (i : X) : p i = w i * w i := (mul_self_sqrt (hp i).le).symm
  obtain ⟨hV,tV⟩ := weight_map hw hw' P
  obtain ⟨hU,tU⟩ := weight_map hw hw' Q
  exact ⟨_,_,scale_joint (projection (preserves h w) P Q) (fun i => (w i)⁻¹),hV,hU,tV,tU⟩

end LogRank.Layers
