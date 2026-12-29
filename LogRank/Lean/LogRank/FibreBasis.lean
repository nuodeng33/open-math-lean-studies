module

public import LogRank.FibreFreeze

/-! Subtracting a combination of selected original columns annihilates a low-rank linear response. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


theorem remove_response [Fintype Y] [Fintype Z] (g : X → Y → Bool)
    (D : (X → ℝ) →ₗ[ℝ] (Z → ℝ)) (hr : (answers (bitMatrix g) D).rank ≤ a) :
    ∃ (b : ℕ) (_ : b ≤ a) (C : X → Bits b) (V : Y → X → ℝ),
      (∀ z, D (V z) = 0) ∧ ∀ x y, C x = C y → ∀ z, g x z = g y z ↔ V z x = V z y := by
  let M := answers (bitMatrix g) D
  obtain ⟨t,u,_,hb⟩ := bounded_cols M
  let L (z : Y) := ∑ i, u z i • (bitMatrix g).col (t i)
  let C (x : X) (i : Fin M.rank) := g x (t i)
  refine ⟨M.rank,hr,C,fun z => (bitMatrix g).col z - L z,fun z => ?_,?_⟩
  · unfold L
    rw [map_sub,map_sum,sub_eq_zero]
    funext v
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    exact (hb v z).symm
  intro x y he z
  have hl : L z x = L z y := by
    simp only [L,Finset.sum_apply,Pi.smul_apply,col_apply,bitMatrix_apply]
    apply sum_congr rfl
    intro i _
    rw [show g x (t i) = g y (t i) from congrFun he i]
  simp only [Pi.sub_apply,hl,sub_left_inj,col_apply]
  cases h : g x z <;> cases h' : g y z <;> simp [h,h']

def component (x₀ : X) (j : Fin s) (V : Input s q X → ℝ) (p : Fin q × X) :=
  V (j,line x₀ p.1 p.2) - V (j,fun _ => x₀)

theorem component_zero (x₀ : X) (j : Fin s) (V : Input s q X → ℝ) (i : Fin q) :
    component x₀ j V (i,x₀) = 0 := by
  have hh : line x₀ i x₀ = fun _ => x₀ := by
    funext k
    by_cases he : k = i <;> simp [line,he]
  simp only [component,hh,sub_self]

end LogRank.Fibre
