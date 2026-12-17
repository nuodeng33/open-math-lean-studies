module

public import O5ReluPrefixAugment
public import MAISSelectionFiniteDescent
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Connect physical mode arithmetic to the archived finite descent. In the
actual nonlinear induction only a preserved subclass of prefixes qualifies:
one cannot assume that arbitrary lists of modes obey the occupied-face
eigenvector identities. -/
open Filter Finset Set
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionNonzeroLimit MAIS.SelectionFaceTaylor
open MAIS.SelectionFiniteDescent
namespace MAIS.O5Exponential
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem evaluate_eq_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : List (ℝ × E)) (t : ℝ) :
    evaluate m t =
      modeSum (univ : Finset (Fin m.length)) (fun j => (m.get j).1) (fun j => (m.get j).2) t := by
  unfold evaluate modeSum
  rw [← List.sum_ofFn]
  let g (u : ℝ × E) := Real.exp (u.1*t) • u.2
  change (m.map g).sum = (List.ofFn (g ∘ m.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]

theorem physical_old_residual_bound {θ : ℝ → Params I G} (hθ : Tendsto θ atTop (𝓝 0))
    (p : PartialExpansion θ)
    (hlo : ∀ j : Fin p.modes.length, lastRate p.modes ≤ (p.modes.get j).1)
    (hneg : ∀ j : Fin p.modes.length, (p.modes.get j).1 < 0) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ t in atTop, ‖centeredLogits (θ t) - centeredLogits (p.approximation t)‖ ≤
        K * ‖p.residual t‖ := by
  classical
  let S : Finset (Fin p.modes.length) := univ
  let r (j : Fin p.modes.length) := (p.modes.get j).1
  let c (j : Fin p.modes.length) := (p.modes.get j).2
  have happ (t : ℝ) : p.approximation t = modeSum S r c t := evaluate_eq_univ _ _
  have ht (t : ℝ) : modeSum S r c t + p.residual t = θ t := by
    rw [← happ]
    unfold PartialExpansion.residual
    abel
  have hsmall : Tendsto (fun t => Real.exp (-(lastRate p.modes) * t) • p.residual t) atTop (𝓝 0) :=
    p.small
  have hup : ∀ᶠ t in atTop, ‖p.approximation t‖ ≤ 1 := by
    have ht' : Tendsto (modeSum S r c) atTop (𝓝 0) := by
      apply tendsto_modeSum_zero S r c
      intro j hj
      exact hneg j
    filter_upwards [(ht'.norm.eventually_lt_const (by simp : ‖(0 : Params I G)‖ < 1))] with t h
    rw [happ]
    exact h.le
  have hθ' : ∀ᶠ t in atTop, ‖θ t‖ ≤ 1 :=
    (hθ.norm.eventually_lt_const (by simp : ‖(0 : Params I G)‖ < 1)).mono (fun _ h => h.le)
  let K := (centeredLip I G : ℝ)
  refine ⟨2*K, by positivity,?_⟩
  filter_upwards [physical_output_remainder S r c p.residual _ (fun j _ => hlo j) hsmall,
    hθ',hup] with t hh h1 h2
  rw [ht, ← happ] at hh
  apply hh.trans
  have hn : ‖θ t‖+‖p.approximation t‖ ≤ 2 := by linarith only [h1,h2]
  change K * (‖θ t‖+‖p.approximation t‖) * ‖p.residual t‖ ≤ _
  rw [mul_comm (2:ℝ) K]
  gcongr

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- It suffices to supply true continuations on the invariant subclass of
physical partial expansions, preserving the invariant as a mode is added. -/
theorem terminal_of_invariant_extraction {θ : ℝ → E} (spectrum : Finset ℝ)
    (V : E → F) (good : PartialExpansion θ → Prop)
    (advance : ∀ p, good p → TerminalCertificate V p ∨ ∃ q, good q ∧ Extracts spectrum p q)
    (p : PartialExpansion θ) (hp : good p) :
    (∀ᶠ t in atTop, V (θ t) = 0) ∨
      ∃ μ : ℝ, ∃ v₀ : F, v₀ ≠ 0 ∧ Tendsto (rescale μ (V ∘ θ)) atTop (𝓝 v₀) ∧
        Tendsto (fun t => unitDirection (V (θ t))) atTop (𝓝 (unitDirection v₀)) := by
  have hex (p : PartialExpansion θ) : good p → ∃ q : PartialExpansion θ, TerminalCertificate V q := by
    refine (measure (remaining (θ := θ) spectrum)).wf.induction
      (C := fun z => good z → ∃ q : PartialExpansion θ, TerminalCertificate V q) p ?_
    intro z ih hz
    rcases advance z hz with h | ⟨q,hq,hstep⟩
    · exact ⟨z,h⟩
    · exact ih q (remaining_decreases hstep) hq
  obtain ⟨q,hq⟩ := hex p hp
  cases hq with
  | zero h => exact Or.inl h
  | scalar μ rate b K v₀ hb hv₀ hAug hP hLip =>
    obtain ⟨_, _, hout, hunit⟩ := auxiliary_scalar_terminal V hAug hb hv₀ hP hLip
    exact Or.inr ⟨μ, v₀, hv₀, hout, hunit⟩

#print axioms physical_old_residual_bound
#print axioms terminal_of_invariant_extraction
end
end MAIS.O5Exponential
