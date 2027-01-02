module

public import LogRank.BrookGradOperator
public import LogRank.BrookIntegralChange
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A fixed differential polynomial can be applied to the tangent even when its input varies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corona

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t r T : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}
    {w τ v : I → ℝ} {X Y : ℝ → I → R} {L : R →ₗ[ℝ] ℝ}

variable {F G : I → FieldOf I}

theorem fire_add (hf : ∀ i, Within k (F i)) (hg : ∀ i, Within k (G i)) :
    fire M d w τ v (F+G) = fire M d w τ v F + fire M d w τ v G := by
  unfold fire shift treat
  simp only [Pi.add_apply, (ConstantOp.word _).add (hf _) (hg _), smul_add,
    Finset.sum_add_distrib,mul_add]

theorem fire_scale (hf : ∀ i, Within k (F i)) (c : ℝ) :
    fire M d w τ v (c • F) = c • fire M d w τ v F := by
  have he (i : I) (n : ℕ) (p : Tape I n) :
      wordPart p (c • F i) = c • wordPart p (F i) := (ConstantOp.word p).scale (hf i) c
  unfold fire shift treat
  simp only [Pi.smul_apply,he,smul_comm _ c,← Finset.smul_sum,mul_smul_comm c]

def short (I : Type) [Fintype I] (k : ℕ) : Submodule ℝ (I → FieldOf I) where
  carrier := {F | ∀ i, Within k (F i)}
  zero_mem' := fun _ => .zero _
  add_mem' := fun h h' i => (h i).add (h' i)
  smul_mem' := fun c _ h i => (h i).smul_real c

theorem linear_fire (M : Matrix I (I × I) ℝ) (d k : ℕ) (w τ v : I → ℝ) :
    ∃ B : (I → FieldOf I) →ₗ[ℝ] FieldOf I,
      ∀ F, (∀ i, Within k (F i)) → B F = fire M d w τ v F := by
  let A : short I k →ₗ[ℝ] FieldOf I := {
    toFun := fun f => fire M d w τ v f.val
    map_add' := fun f g => fire_add (k := k) f.property g.property
    map_smul' := fun c f => fire_scale (k := k) f.property c }
  obtain ⟨B,hB⟩ := A.exists_extend
  exact ⟨B, fun F hF => LinearMap.congr_fun hB ⟨F,hF⟩⟩

theorem fire_slope {A : ℝ → I → FieldOf I}
    (h : ∀ i, Tangent (fun s => A s i) (G i) t)
    (ha : ∀ s i, Within k (A s i)) (hg : ∀ i, Within k (G i))
    (M : Matrix I (I × I) ℝ) (d : ℕ) (w τ v : I → ℝ) :
    Tangent (fun s => fire M d w τ v (A s)) (fire M d w τ v G) t := by
  obtain ⟨B,hB⟩ := linear_fire M d k w τ v
  have hB' := ((Tangent.of_pi (v := A) h).map B)
  simpa only [hB G hg, fun s => hB (A s) (ha s)] using hB'

end LogRank.Corona
