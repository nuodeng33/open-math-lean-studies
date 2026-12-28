module

public import LogRank.NilDeform
public import LogRank.NilCubeBasic

/-! On a two-point cube each repetition of a letter contributes a factor of the scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression
variable [DecidableEq Z] {τ : ℝ}

def shorter (a : Key Z d) (i : Z) : Key Z d :=
  ⟨a.val.erase i,List.erase_sublist.length_le.trans a.property⟩

theorem repeat_eval (x : Finset Z) (a : Key Z d) (i : Z)
    (ha : 1 < a.val.count i) :
    Jet.eval (nodes Z τ x - nodes Z τ ∅) a =
      τ * Jet.eval (nodes Z τ x - nodes Z τ ∅) (shorter a i) := by
  have hi : i ∈ a.val := List.count_pos_iff.mp (by omega)
  have hj : i ∈ a.val.erase i := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  rw [nodes_empty,sub_zero]
  change (a.val.map (nodes Z τ x)).prod = τ * ((a.val.erase i).map (nodes Z τ x)).prod
  rw [((List.perm_cons_erase hi).map (nodes Z τ x)).prod_eq,List.map_cons,List.prod_cons]
  rcases nodes_choice τ x i with h|h
  · have hz : ((a.val.erase i).map (nodes Z τ x)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨i,hj,h⟩)
    rw [hz,mul_zero,mul_zero]
  rw [h]

def Consistent (τ : ℝ) (v : Key Z d → ℝ) : Prop :=
  central v ∧ ∀ (a : Key Z d) i, 1 < a.val.count i → v a = τ * v (shorter a i)

theorem compatible {v : Key Z d → ℝ} (hv : v ∈ space (nodes Z τ) ∅) :
    Consistent τ v := by
  constructor
  · apply central_of_span
    refine (Submodule.span_le.mpr ?_ : space (nodes Z τ) ∅ ≤
      Submodule.span ℝ (Set.range (Jet.eval (Z := Z) (d := d)))) hv
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨_,rfl⟩
  intro a i ha
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    exact repeat_eval x a i ha
  | zero => simp
  | add v w _ _ hv hw => rw [Pi.add_apply,Pi.add_apply,hv,hw,mul_add]
  | smul c v _ hv => rw [Pi.smul_apply,Pi.smul_apply,hv,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem Consistent.at_zero {v : Key Z d → ℝ} (h : Consistent 0 v) : Bounded 1 v := by
  intro a hn i
  by_contra! hh
  exact hn ((h.2 a i hh).trans (zero_mul _))

end LogRank.NilTest
