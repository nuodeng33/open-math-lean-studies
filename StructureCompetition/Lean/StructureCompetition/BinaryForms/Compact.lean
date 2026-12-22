module

public import StructureCompetition.BinaryForms.Taylor

/-! Local estimates on one projective period give one common positive-time spectral bound. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real
variable {d : ℕ} {P Q H : ℝ[X]}

def trial (P Q H : ℝ[X]) (t : ℝ) := P+t • Q+t^2 • H

theorem trial_zero (P Q H : ℝ[X]) : trial P Q H 0=P := by simp [trial]

theorem trial_form (h : Form d P) (hq : Form d Q) (hh : Form d H) (t : ℝ) :
    Form d (trial P Q H t) := (h.add (hq.scale _)).add (hh.scale _)

theorem trace_trial (d : ℕ) (P Q H : ℝ[X]) (t x : ℝ) :
    traceForm d (trial P Q H t) x =
      traceForm d P x+t*traceForm d Q x+t^2*traceForm d H x := by
  rw [trial,trace_add,trace_add,trace_scale,trace_scale]

theorem trial_continuous (d : ℕ) (P Q H : ℝ[X]) :
    Continuous (fun z : ℝ × ℝ => traceForm d (trial P Q H z.1) z.2) := by
  simp_rw [trace_trial]
  exact ((trace_continuous _ _).comp continuous_snd |>.add
    (continuous_fst.mul ((trace_continuous _ _).comp continuous_snd))).add
    ((continuous_fst.pow 2).mul ((trace_continuous _ _).comp continuous_snd))

def NearBound (d : ℕ) (F : ℝ → ℝ[X]) (g : ℝ → ℝ) (s : ℝ) :=
  ∀ᶠ z : ℝ × ℝ in 𝓝 (0,s), 0<z.1 → |traceForm d (F z.1) z.2|≤g z.1

theorem compact_bound {F : ℝ → ℝ[X]} {g : ℝ → ℝ} (h : ∀ s∈period, NearBound d F g s) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), spectral d (F t) ≤ g t := by
  have h' : ∀ s∈Set.Icc (-(π/2)) (π/2), NearBound d F g s := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl|ht
    · let f (z : ℝ × ℝ) := (z.1,z.2+π)
      have hf : Continuous f := by unfold f;fun_prop
      have hv : Tendsto f (𝓝 (0,-(π/2))) (𝓝 (0,π/2)) := by
        have he : f (0,-(π/2))=(0,π/2) := Prod.ext rfl (by dsimp [f];ring)
        exact he ▸ hf.continuousAt (x := (0,-(π/2)))
      filter_upwards [hv.eventually (h _ vertical_mem)] with z hz ht
      have e := hz ht
      change |traceForm d (F z.1) (z.2+π)| ≤ g z.1 at e
      rwa [antipodal,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at e
    exact h s ⟨ht,hs.2⟩
  have he := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun t x => 0<t → |traceForm d (F t) x| ≤ g t) h'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  obtain ⟨x,hx,hv⟩ := spectral_contact d (F t)
  exact hv.symm.trans_le (ht x (period_mem hx) hp)

theorem inactive_bound (hf : Feasible d P) {s : ℝ} (h : ¬Active d P s) (Q H : ℝ[X]) :
    NearBound d (trial P Q H) (fun _ => 1) s := by
  have hs : |traceForm d P s|<1 := lt_of_le_of_ne ((trace_le d P s).trans hf) h
  have hp : |traceForm d (trial P Q H 0) s|<1 := by rwa [trial_zero]
  have ht := (trial_continuous d P Q H).abs.continuousAt (x := (0,s))
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with _ e _
  exact le_of_lt e

end
end StructureCompetition.BinaryForms
