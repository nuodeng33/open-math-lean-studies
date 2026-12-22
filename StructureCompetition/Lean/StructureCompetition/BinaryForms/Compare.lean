module

public import StructureCompetition.BinaryForms.Compact

/-! Second-order comparison by a moving rotation and its alternative at inward-pointing contacts. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P Q H : ℝ[X]} {x : ℝ}

def RotationAt (d : ℕ) (P Q H : ℝ[X]) (s : ℝ) : Prop :=
  ∃ a : ℝ → ℝ, ContinuousAt a s ∧
    (∀ᶠ x in 𝓝 s, traceForm d Q x=a x*traceForm d (rotor d P) x) ∧
    traceForm d H s=(a s)^2 * traceForm d (rotor d (rotor d P)) s / 2

def InwardAt (d : ℕ) (P Q H : ℝ[X]) (s : ℝ) :=
  NearBound d (trial P Q H) (fun _ => 1) s

def Compares (d : ℕ) (P Q H : ℝ[X]) :=
  ∀ s∈contacts d P, RotationAt d P Q H s ∨ InwardAt d P Q H s

theorem small_intermediate {s : ℝ} {F : ℝ × ℝ → ℝ} (hc : ContinuousAt F (0,s))
    (hz : F (0,s)=0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ z in 𝓝 ((0:ℝ),s), ∀ u ∈ Ioo (0:ℝ) z.1, |F (u,z.2)|<ε := by
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc ε he
  filter_upwards [Metric.ball_mem_nhds ((0:ℝ),s) hr] with z hz' u hu
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hz'
  have hy : dist (u,z.2) ((0:ℝ),s)<r := by
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨?_,hz'.2⟩
    rw [Real.dist_eq,sub_zero,abs_of_pos hu.1]
    exact hu.2.trans ((le_abs_self _).trans_lt hz'.1)
  have ht := h hy
  rwa [hz,Real.dist_eq,sub_zero] at ht

theorem RotationAt.bound (h : RotationAt d P Q H x) (hp : Form d P) (hf : Feasible d P)
    {ε : ℝ} (he : 0<ε) :
    NearBound d (trial P Q H) (fun t => 1+ε*t^2) x := by
  obtain ⟨a,ha,hq,hh⟩ := h
  let F (z : ℝ × ℝ) := traceForm d H z.2 -
    (a z.2)^2 * traceForm d (rotor d (rotor d P)) (z.2+z.1*a z.2) / 2
  have hc : ContinuousAt F (0,x) := by
    have hx : ContinuousAt Prod.snd ((0:ℝ),x) := continuous_snd.continuousAt
    have ha' : ContinuousAt (fun z : ℝ × ℝ => a z.2) (0,x) := ha.comp hx
    have ht : ContinuousAt (fun z : ℝ × ℝ => z.2+z.1*a z.2) (0,x) :=
      hx.add (continuous_fst.continuousAt.mul ha')
    exact ((trace_continuous d H).comp continuous_snd).continuousAt.sub
      (((ha'.pow 2).mul ((trace_continuous _ _).continuousAt.comp ht)).div_const 2)
  have hz : F (0,x)=0 := by simp [F,hh]
  have hw := (continuous_snd.continuousAt (x := ((0:ℝ),x))).eventually hq
  filter_upwards [small_intermediate hc hz he,hw] with z hz' hq' ht
  obtain ⟨u,hu,htay⟩ := trace_taylor hp z.2 (a z.2) ht
  have h₁ := (trace_le d P (z.2+z.1*a z.2)).trans hf
  have h₂ := (hz' u hu).le
  have eq : traceForm d (trial P Q H z.1) z.2 =
      traceForm d P (z.2+z.1*a z.2)+z.1^2*F (u,z.2) := by
    rw [trace_trial,hq',htay]
    unfold F
    dsimp only
    ring
  rw [eq,mul_comm ε]
  refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

theorem Compares.bound (h : Compares d P Q H) (hp : Form d P) (hf : Feasible d P)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), spectral d (trial P Q H t) ≤ 1+ε*t^2 := by
  apply compact_bound
  intro s hs
  have cheap : InwardAt d P Q H s → NearBound d (trial P Q H) (fun t => 1+ε*t^2) s := by
    intro hu
    filter_upwards [hu] with z hz ht
    exact (hz ht).trans (le_add_of_nonneg_right (by positivity))
  by_cases e : Active d P s
  · exact (h s ⟨hs,e⟩).elim (fun hv => hv.bound hp hf he) cheap
  exact cheap (inactive_bound hf e Q H)

end
end StructureCompetition.BinaryForms
