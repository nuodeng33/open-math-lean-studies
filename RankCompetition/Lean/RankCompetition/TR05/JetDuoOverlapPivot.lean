module

public import RankCompetition.TR05.JetDuoInitial

/-!
Diagonal columns can survive an overlap. Only one coordinate per diagonal must stay free.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

variable {x : ℕ → A} {y : ℕ → B} {W : Space A B} {R : Region A B}
    [Fintype A] [Fintype B]

theorem reserve_diag (hw : Stock W d R) (hx : Distinct x s) (hy : Distinct y s)
    (hd : ∀ k < s, diag x y k ∈ W) (hf : ∀ k < s, ¬R (x 0) (y k)) :
    d+s ≤ finrank ℝ W := by
  obtain ⟨U,hu,he,hb⟩ := hw
  let f (j : Fin s) := diag x y j.val
  let T := U.subtype.coprod (Fintype.linearCombination ℝ f)
  have hr : T.range ≤ W := by
    rintro _ ⟨⟨u,c⟩,rfl⟩
    change u.val + Fintype.linearCombination ℝ f c ∈ W
    rw [Fintype.linearCombination_apply]
    exact W.add_mem (hu u.property) (W.sum_mem fun j _ => W.smul_mem _ (hd _ j.isLt))
  have read (u : U) (c : Fin s → ℝ) (p : Fin s) : T (u,c) (x 0,y p.val) = c p := by
    change (u.val + Fintype.linearCombination ℝ f c) (x 0,y p.val) = c p
    rw [Pi.add_apply,hb _ u.property _ _ (hf _ p.isLt),zero_add,Fintype.linearCombination_apply]
    simp only [Grid,Finset.sum_apply, Pi.smul_apply,smul_eq_mul,f,read_diag hx hy]
    simp
  have hi : Function.Injective T := by
    rintro ⟨u,c⟩ ⟨v,c'⟩ e
    have ha : c = c' := funext fun p =>
      (read _ _ p).symm.trans ((congrFun e (x 0,y p.val)).trans (read _ _ p))
    subst c'
    change u.val + Fintype.linearCombination ℝ f c = v.val + Fintype.linearCombination ℝ f c at e
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  have h := Submodule.finrank_mono hr
  rwa [LinearMap.finrank_range_of_inj hi,finrank_prod,finrank_pi,Fintype.card_fin,he] at h

end Duo

end RankCompetition.TR05.Jet
