module

public import RankCompetition.TR05.JetDuoOverlapShell

/-!
Use a boundary column of the unoccupied rectangle instead of a boundary row.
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

theorem read_end (hx : Distinct x s) (hy : Distinct y s) (i j : Fin s) :
    diag x y i.val (x j.val,y 0) = if j=i then 1 else 0 := by
  unfold Circuit.diag
  simp only [Grid,Finset.sum_apply]
  rw [sum_eq_single_of_mem i.val (by simp)]
  · have he : x j.val = x i.val ↔ j=i := ⟨fun e => Fin.ext (hx _ j.isLt _ i.isLt e),
      fun e => by rw [e]⟩
    simp [unitCell,Pi.single_apply,he]
  intro k hk hn
  have hl := mem_range.mp hk
  have h : (x j.val,y 0) ≠ (x k,y (i.val-k)) := by
    intro e
    have := hy 0 (by omega) (i.val-k) (by omega) (congrArg Prod.snd e)
    omega
  exact Pi.single_eq_of_ne h _

variable [Fintype A] [Fintype B]
theorem reserve_end (hw : Stock W d R) (hx : Distinct x s) (hy : Distinct y s)
    (hd : ∀ k < s, diag x y k ∈ W) (hf : ∀ k < s, ¬R (x k) (y 0)) :
    d+s ≤ finrank ℝ W := by
  obtain ⟨U,hu,he,hb⟩ := hw
  let f (j : Fin s) := diag x y j.val
  let T := U.subtype.coprod (Fintype.linearCombination ℝ f)
  have hr : T.range ≤ W := by
    rintro _ ⟨⟨u,c⟩,rfl⟩
    change u.val + Fintype.linearCombination ℝ f c ∈ W
    rw [Fintype.linearCombination_apply]
    exact W.add_mem (hu u.property) (W.sum_mem fun j _ => W.smul_mem _ (hd _ j.isLt))
  have read (u : U) (c : Fin s → ℝ) (p : Fin s) : T (u,c) (x p.val,y 0) = c p := by
    change (u.val + Fintype.linearCombination ℝ f c) (x p.val,y 0) = c p
    rw [Pi.add_apply,hb _ u.property _ _ (hf _ p.isLt),zero_add,Fintype.linearCombination_apply]
    simp only [Grid,Finset.sum_apply, Pi.smul_apply,smul_eq_mul,f,read_end hx hy]
    simp
  have hi : Function.Injective T := by
    rintro ⟨u,c⟩ ⟨v,c'⟩ e
    have ha : c = c' := funext fun p =>
      (read _ _ p).symm.trans ((congrFun e (x p.val,y 0)).trans (read _ _ p))
    subst c'
    change u.val + Fintype.linearCombination ℝ f c = v.val + Fintype.linearCombination ℝ f c at e
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  have h := Submodule.finrank_mono hr
  rwa [LinearMap.finrank_range_of_inj hi,finrank_prod,finrank_pi,Fintype.card_fin,he] at h

end Duo

end RankCompetition.TR05.Jet
