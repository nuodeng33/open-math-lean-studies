module

public import LogRank.Equinox
public import LogRank.EquinoxTrace
public import LogRank.CanopyEasy

/-! Failure of a depth bound gives an injective restriction with no large cheap subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


variable [Fintype X] [Fintype Y] {a b t m : ℕ}

def cost (r b m : ℕ) := height r * (b + m + 1 + height r) + 3

def Resistant (f : X → Y → Bool) (b m : ℕ) : Prop :=
  ∀ (U : Finset X) (T : Finset Y),
    Fintype.card X ≤ 2^b * U.card → Fintype.card Y ≤ 2^b * T.card →
      m < detCommComplexity (cut f U T)

theorem restrict (hf : (commMatrix f).rank ≤ r) (hc : cost r b m < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (p : J ↪ Y),
      let g := fun i j => f (l i) (p j)
      (commMatrix g).rank ≤ r ∧ Resistant g b m := by
  by_contra h
  have hh : Each f (b+m+1) := by
    intro I J _ _ _ _ l p
    let g := fun i j => f (l i) (p j)
    have hr : (commMatrix g).rank ≤ r := (rank_pullInputs f l p).trans hf
    have hh' : ¬ Resistant g b m := fun h' => h ⟨I,J,inferInstance,inferInstance,
      inferInstance,inferInstance,l,p,hr,h'⟩
    unfold Resistant at hh'
    push Not at hh'
    obtain ⟨U,T,hU,hT,hd⟩ := hh'
    exact ⟨U,T,b,m,hU,hT,le_rfl,(computes_min _).weaken hd⟩
  have hsize : (bitMatrix f).rank ≤ 2^height r+1 :=
    hf.trans ((lt_two_height _).le.trans (by omega))
  exact hc.not_ge (hh.cost hf hsize).cost_le

end LogRank.Equinox
