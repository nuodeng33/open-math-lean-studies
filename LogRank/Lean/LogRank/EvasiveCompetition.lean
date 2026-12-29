module

public import LogRank.EvasivePanels

/-! Two-color competition on the very same maximum-depth square, under arbitrary admissible menu observations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open BlockLift StructureCompetition
variable {F : Fin m → Fin m → Bool} {g : ℕ}

theorem gap (hp : Both F r 8) (hr : (commMatrix F).rank = r) (hr' : 2 ≤ r)
    (a : Bool) (hk : 0 < k) (hm : (k+1)*r ≤ m) : SwitchGap F a k := by
  have ha : a.toNat ≤ 1 := by cases a <;> decide
  have h : ¬ Covers F a k :=
    fun hh => panels hp hr hr' (k := a.toNat) (by omega) hm
      (Panels.of_cover hh)
  exact ⟨h,(no_cover_iff_gap _ _ hk).mp h,rect_adaptive _ _,fun obs => obs.gap hk h⟩

def SmallGap (F : Fin m → Fin m → Bool) (r : ℕ) :=
  ∃ (a : Bool) (k : ℕ), 0 < k ∧ (k+1)*r ≤ m ∧
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (U : J → Set ℝ) (K : Set ℝ) (δ : ℝ),
      MenuObservation F a U K δ ∧ W U K k - W_inf U K < 1-4*δ

theorem SmallGap.excludes (h : SmallGap F r) (hr : (commMatrix F).rank = r) (hr' : 2 ≤ r) :
    ¬ Both F r 8 := by
  obtain ⟨a,k,hk,hm,J,hj,hn,U,K,δ,obs,he⟩ := h
  exact fun hp => he.not_ge ((gap hp hr hr' a hk hm).robust obs).2.1

theorem smallGap_of_cover {a : Bool} (hc : Covers F a k) (hk : 0 < k)
    (hm : (k+1)*r ≤ m) : SmallGap F r := by
  have ho := Periods.faithful_menu F a
  refine ⟨a,k,hk,hm,LegalRect F a,inferInstance,inferInstance,_,_,_,ho,?_⟩
  rw [rect_adaptive]
  linarith only [ho.encode hk hc]

end LogRank.Evasive
