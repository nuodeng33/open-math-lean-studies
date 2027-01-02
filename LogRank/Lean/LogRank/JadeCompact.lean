module

public import LogRank.NilContinuity
public import LogRank.FoldAngle

/-! Select an extremal tuple on the product of closed unit balls, using the sum as a secondary objective. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Compression Square
open Fold (size size_nn size_sq ray ray_le ray_unit)
variable {I : Type} [Fintype I] {x y z v : I → ℝ} {M c : ℝ} {q : (I → ℝ) → ℝ}


variable {s : ℕ}

theorem compact_ball (I : Type) [Fintype I] : IsCompact {x : I → ℝ | en x ≤ 1} := by
  have hb : IsCompact {x : I → ℝ | ∀ i, x i ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply hb.of_isClosed_subset (isClosed_le (NilTest.cont_en continuous_id) continuous_const)
  intro x hx i
  apply abs_le.mp
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  apply le_trans _ (show en x ≤ 1 from hx)
  rw [en_sum]
  exact single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)

def merit (x : Fin s → I → ℝ) := en (∑ i, x i)

theorem champion {g : (Fin s → I → ℝ) → ℝ} (hg : Continuous g) :
    ∃ x, (∀ i, en (x i) ≤ 1) ∧
      (∀ y, (∀ i, en (y i) ≤ 1) → g y ≤ g x) ∧
      ∀ y, (∀ i, en (y i) ≤ 1) → g y = g x → merit y ≤ merit x := by
  let U := {x : Fin s → I → ℝ | ∀ i, en (x i) ≤ 1}
  have hu : IsCompact U := isCompact_pi_infinite fun _ => compact_ball I
  have h₀ : U.Nonempty := ⟨0,fun _ => by simp [en]⟩
  obtain ⟨x,hx,h⟩ := hu.exists_isMaxOn h₀ hg.continuousOn
  have ht : Continuous (merit (I := I) (s := s)) :=
    NilTest.cont_en (continuous_finsetSum _ fun i _ => continuous_apply i)
  obtain ⟨y,⟨hy,he⟩,hm⟩ := (hu.inter_right (isClosed_eq hg
    (continuous_const (y := g x)))).exists_isMaxOn ⟨x,hx,rfl⟩ ht.continuousOn
  change g y = g x at he
  exact ⟨y,hy,fun _ hz => (h hz).trans_eq he.symm,fun _ hz hzy => hm ⟨hz,hzy.trans he⟩⟩

end LogRank.Jade
