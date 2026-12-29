module

public import RankCompetition.TR05.JetTranslate

/-!
A failure of radial growth keeps the entire translated polynomial curve in the initial span.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q] (H : Chart K Q)
    (U : Submodule ℝ (Q → ℝ)) (q l : ℕ) (p : K → ℝ[X])

omit [Fintype K] [Fintype Q] in
theorem escape (x : K → ℝ) (hq : q ≤ l) : ∃ f,
    window H U q l p ≤ window H U q l f ∧ rolling (basePoly H.mask f) 1 0 = H.val x := by
  let f (j : K) := p j + X^l * C (x j - (p j).eval 1)
  have he (j : K) : red l (f j) = red l (p j) := by
    rw [red_eq]
    exact ⟨C (x j - (p j).eval 1),by unfold f; ring⟩
  refine ⟨f,window_le _ _ _ _ _ (old_window ..) ?_ ?_,?_⟩
  · intro j hj
    have hm : term (basePoly H.mask f) j = term (basePoly H.mask p) j := by
      funext z
      have hh : red l (basePoly H.mask f z) = red l (basePoly H.mask p z) := by
        simp only [basePoly,map_prod,he]
      have hg := X_pow_dvd_iff.mp (red_eq.mp hh) j hj
      rw [coeff_sub] at hg
      exact sub_eq_zero.mp hg
    rw [← hm]
    exact window_base _ _ _ _ _ hj
  · intro k j hj
    rw [← same_angle H p he k (hj.trans_le hq)]
    exact window_angle _ _ _ _ _ k hj
  funext z
  rw [rolling_eval]
  simp [basePoly,eval_prod,f,Chart.val,Chart.m]

omit [Fintype K] in
theorem bounded_window {d : ℕ} (hw : ∀ f, finrank ℝ (window H U q (l+1) f) ≤ d) :
    finrank ℝ (window H U q l p) ≤ d :=
  (Submodule.finrank_mono (window_mono H U q l p)).trans (hw p)

theorem frozen_window (hq : 2*q ≤ l) (hl : 0 < l) {d : ℕ}
    (hd : d ≤ finrank ℝ (window H U q l p))
    (hw : ∀ f, finrank ℝ (window H U q (l+1) f) ≤ d) :
    rolling (basePoly H.mask p) 1 0 ∈ window H U q l p := by
  let B := translateFrame H U q l p
  have he : (B 0).range = window H U q l p := by
    rw [translateFrame_range]
    rw [show shift p 0 = p from funext fun i => taylor_zero _]
  have h₀ : d ≤ finrank ℝ (B 0).range := he.symm ▸ hd
  have hm : Growth.Maximal B 0 := by
    intro t
    refine le_trans ?_ h₀
    rw [translateFrame_range]
    exact bounded_window H U q l _ hw
  have hf (t : ℝ) (ht : Growth.Maximal B t) : Flat B t 1 := by
    have ha := h₀.trans (ht 0)
    rw [translateFrame_range] at ha
    apply flat_motion
    intro i
    change _ ∈ (translateFrame H U q l p t).range
    rw [translateFrame_range]
    cases i with
    | none =>
      rw [move_value]
      exact window_member _ _ _ _ _ ha (hw _)
    | some k =>
      rw [move_part]
      exact angle_forced _ _ _ _ hq ha hw
  have hw' := flat_line (B:=B) (motion_poly _ _ _) hm hf 1
  rw [he] at hw'
  exact hw' (motion_member U (lengths K q l) (tracks H p) 1 none hl)

end RankCompetition.TR05.Jet
