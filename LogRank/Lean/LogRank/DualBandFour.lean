module

public import LogRank.DualBandHyperplane

/-! Two orthogonal directions on four coordinates. Unit weights give the endpoint and weights two give the symmetric optimum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module

def axis (p : Fin 4 ↪ X) (a b : ℝ) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun v := a*(v (p 0)-v (p 3))+b*(v (p 1)-v (p 2))
  map_add' v w := by simp only [Pi.add_apply];ring
  map_smul' a z := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def up (p : Fin 4 ↪ X) (i : Fin 4) (x : X) : ℝ :=
  if x = p 0 ∨ x = p i then 1 else -1

theorem up_abs (p : Fin 4 ↪ X) (i : Fin 4) (x : X) : |up p i x| ≤ 1 := by
  unfold up
  split <;> norm_num

theorem up₁ (p : Fin 4 ↪ X) (a : ℝ) : axis p a 1 (up p 1) = 2*a+2 := by
  norm_num [axis,up,p.injective.eq_iff]
  ring

theorem up₂ (p : Fin 4 ↪ X) (a : ℝ) : axis p 1 (-a) (up p 2) = 2*a+2 := by
  norm_num [axis,up,p.injective.eq_iff]
  ring

theorem vertices (p : Fin 4 ↪ X) (w : X → Bool) :
    (|axis p 1 1 (bit w)| ≤ 0 ∨ |axis p 1 (-1) (bit w)| ≤ 1) ∧
    (|axis p 2 1 (bit w)| ≤ 1 ∨ |axis p 1 (-2) (bit w)| ≤ 1) := by
  simp only [axis,LinearMap.coe_mk,AddHom.coe_mk,bit]
  cases w (p 0) <;> cases w (p 1) <;> cases w (p 2) <;> cases w (p 3) <;> norm_num

variable [Fintype X]

def Region (X : Type) [Fintype X] (r s : ℝ) :=
  ∃ U V : Submodule ℝ (X → ℝ), finrank ℝ U < Fintype.card X ∧
    finrank ℝ V < Fintype.card X ∧ ∀ w, Fits U w r ∨ Fits V w s

theorem build (p : Fin 4 ↪ X) {a r s : ℝ} (ha : 0 < 2*a+2)
    (h : ∀ w, |axis p a 1 (bit w)| ≤ (2*a+2)*r ∨
      |axis p 1 (-a) (bit w)| ≤ (2*a+2)*s) : Region X r s := by
  refine ⟨_,_,proper (ne_of_eq_of_ne (up₁ p a) ha.ne'),
    proper (ne_of_eq_of_ne (up₂ p a) ha.ne'),fun w => ?_⟩
  exact (h w).imp (adjust (up_abs p 1) (up₁ p a) ha)
    (adjust (up_abs p 2) (up₂ p a) ha)

end LogRank.DualBand
