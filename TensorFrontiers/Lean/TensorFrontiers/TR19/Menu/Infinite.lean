module

public import TensorFrontiers.TR19.Menu.Basic

/-!
# The unlimited dictionary and the monotone limit

Nearest-line projection and the two attained tensor extrema identify the
unlimited error. The general compact-target convergence theorem then applies.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open StructureCompetition Filter
open scoped RealInnerProductSpace

variable {d : ℕ} (n : Fin d → ℕ) (hn : ∀ i, 0 < n i)

include hn

theorem global_error {T : Space n} (hT : T ∈ K n) :
    Metric.infDist T (globalClosure (S n)) = Real.sqrt (1 - spectral n T.ofLp ^ 2) := by
  obtain ⟨x,hx,heq⟩ := spectral_attained n hn T.ofLp
  let w : Direction n := ⟨x,hx⟩
  apply le_antisymm
  · apply (infDist_globalClosure_le_strategyErr (S n) w T (S_nonempty n w)).trans
    rw [strategy_error n hT, inner_atom, ← heq, sq_abs]
  · have hne : (⋃ i, S n i).Nonempty := by
      obtain ⟨y,hy⟩ := S_nonempty n w
      exact ⟨y,Set.mem_iUnion.mpr ⟨w,hy⟩⟩
    rw [globalClosure, Metric.infDist_closure]
    apply (Metric.le_infDist hne).mpr
    intro y hy
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hy
    obtain ⟨r,rfl⟩ := hv
    refine le_trans ?_ (dist_line_lower n hT v r)
    apply Real.sqrt_le_sqrt
    rw [inner_atom]
    exact sub_le_sub_left (sq_le_sq.mpr ((abs_contract_le_spectral n hn T.ofLp _
      v.property).trans (le_abs_self _))) _

/-- The worst distance to the unrestricted rank-one cone. -/
theorem W_inf_eq :
    W_inf (S n) (K n) = Real.sqrt (1 - tau n ^ 2) := by
  obtain ⟨U,hU,heq,hmax⟩ :=
    exists_max_infDist_globalClosure (S n) (K_compact n) (K_nonempty n hn)
  apply le_antisymm
  · rw [← heq, global_error n hn hU]
    have hu : tau n ≤ spectral n U.ofLp := by
      simpa [(mem_K n U).mp hU] using (tau_isGreatest n hn).1 U.ofLp
    exact Real.sqrt_le_sqrt (sub_le_sub_left
      ((sq_le_sq₀ (tau_pos n hn).le (spectral_nonneg n hn _)).mpr hu) _)
  · obtain ⟨T,hT,ht⟩ := tau_attained n hn
    have hm : WithLp.toLp 2 T ∈ K n := (mem_K n _).mpr hT
    have h := hmax _ hm
    rwa [global_error n hn hm, WithLp.ofLp_toLp, ht] at h

/-- This is the monograph's compact-target convergence theorem applied to
the fixed dictionary of lines, with the limit identified explicitly. -/
theorem tendsto_W :
    Tendsto (fun j => W (S n) (K n) j) atTop (nhds (Real.sqrt (1 - tau n ^ 2))) := by
  let _ : Nonempty (Direction n) := direction_nonempty n hn
  rw [← W_inf_eq n hn]
  exact StructureCompetition.tendsto_W_atTop (S n) (K_compact n) (K_nonempty n hn)
    (S_nonempty n)

theorem W_antitone {j l : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) :
    W (S n) (K n) l ≤ W (S n) (K n) j := by
  let _ : Nonempty (Direction n) := direction_nonempty n hn
  exact StructureCompetition.W_antitone (S n) (K_compact n) (K_nonempty n hn) hj hjl

theorem W_le_one {j : ℕ} (hj : 1 ≤ j) : W (S n) (K n) j ≤ 1 := by
  obtain ⟨x⟩ := direction_nonempty n hn
  have hT := Finset.singleton_nonempty x
  apply (W_le_menuErr (S n) (K_compact n) (K_nonempty n hn) {x} hT
    (by simpa using hj)).trans
  apply (menuErr_le_iff (S n) (K_nonempty n hn) {x} hT 1 (K_compact n)).mpr
  intro T hT'
  apply (Finset.inf'_le (f := fun y => strategyErr (S n) y T) (Finset.mem_singleton_self x)).trans
  rw [strategy_error n hT']
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact sub_le_self _ (sq_nonneg _)⟩

end TensorFrontiers.TR19.Menu
