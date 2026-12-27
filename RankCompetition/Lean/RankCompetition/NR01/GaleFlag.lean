module

public import RankCompetition.NR01.OddShelling

/-!
# Simultaneous perturbations of complementary six-dimensional lifts
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

abbrev E := Fin 9 → ℝ

def General (V : Submodule ℝ E) : Prop :=
  ∀ S : Finset (Fin 9), S.card = 6 → Slice.BasisSet V S

def Perp (V : Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | ∀ v ∈ V, Slice.weight x v = 0}
  zero_mem' := by
    intro v _
    simp [Slice.weight_apply]
  add_mem' := by
    intro x y hx hy v hv
    rw [Slice.weight_apply]
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    rw [← Slice.weight_apply,← Slice.weight_apply,hx v hv,hy v hv,add_zero]
  smul_mem' := by
    intro r x hx v hv
    rw [Slice.weight_apply]
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    rw [← Slice.weight_apply,hx v hv,mul_zero]

structure Perturbation (V W : Submodule ℝ E) where
  A : ℕ → E ≃ₗ[ℝ] E
  B : ℕ → E ≃ₗ[ℝ] E
  pair : ∀ n x y, Slice.weight (A n x) (B n y) = Slice.weight x y
  tendA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 x)
  tendB : ∀ y, Tendsto (fun n => B n y) atTop (𝓝 y)
  left : ∀ n, General (V.map (A n).toLinearMap)
  right : ∀ n, General (W.map (B n).toLinearMap)
  flag : ∀ n, Perp (V.map (A n).toLinearMap) ≤ W.map (B n).toLinearMap


end RankCompetition.NR01.Gale.Flag
