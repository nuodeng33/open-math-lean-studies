module

public import LogRank.NilPairing

/-! The coefficient functionals used below are in the actual span of real evaluations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open MvPolynomial
variable [DecidableEq Z]
open Jet Matrix
variable [Fintype Z] {u v f : Key Z d → ℝ}

omit [Fintype Z] in
theorem full_monomial (S : Finset Z) :
    full S = monomial (Multiset.toFinsupp S.val) 1 := by
  induction S using Finset.induction_on with
  | empty => simp [full]
  | @insert i S hi ih =>
    have he : (insert i S).val = {i} + S.val := by
      rw [Multiset.singleton_add,Finset.insert_val_of_notMem hi]
    rw [he,map_add,Multiset.toFinsupp_singleton,add_comm,monomial_add_single,pow_one,
      ← ih,full,full,prod_insert hi,mul_comm]

omit [Fintype Z] in
theorem one_upper (S : Finset Z) (i : Z) : Multiset.toFinsupp S.val i ≤ 1 := by
  rw [Multiset.toFinsupp_apply]
  by_cases h : i ∈ S
  · exact (Multiset.count_eq_one_of_mem S.nodup h).le
  exact (Multiset.count_eq_zero_of_notMem h).trans_le (by decide)

omit [DecidableEq Z] in
theorem moment_span (hc : Square.central v) :
    v ∈ Submodule.span ℝ (Set.range (Jet.eval (Z := Z) (d := d))) := by
  let D := Submodule.span ℝ (Set.range (Jet.eval (Z := Z) (d := d)))
  obtain ⟨U⟩ := Angle.frameOfSpace D
  let h := v - U.op *ᵥ v
  have hz (u : Key Z d → ℝ) (hu : u ∈ D) : u ⬝ᵥ h = 0 := by
    unfold h
    rw [dotProduct_sub,dotProduct_mulVec,← mulVec_transpose,U.trans,U.fix hu,sub_self]
  have he : ordinary h = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [ordinary_eval,map_zero]
    exact hz _ (Submodule.subset_span ⟨z,rfl⟩)
  have hd : Bounded d v := fun a _ i => (List.count_le_length (a := i)).trans a.property
  have hp := dot_zero (f := h) hc hd (by rw [he,map_zero])
  have ha : U.op *ᵥ v ∈ D := U.image.le ⟨v,rfl⟩
  have hh : h = 0 := by
    apply dotProduct_self_eq_zero.mp
    conv_rhs => rw [← sub_self (0:ℝ)]
    conv_lhs => rhs; unfold h
    rw [dotProduct_sub,hp,dotProduct_comm h,hz _ ha]
  exact (sub_eq_zero.mp hh).symm ▸ ha

end LogRank.NilTest
