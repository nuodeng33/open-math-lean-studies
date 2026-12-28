module

public import StructureCompetition.BinaryForms.Variation

/-! Interpolating a single second-order correction for two complementary angular velocities. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P Q R : ℝ[X]}

theorem LocalMaximum.coupled (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hq : Form d Q) (hr : Form d R) (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, a t^2+b t^2=1)
    (hv : ∀ t, traceForm d Q t=a t*traceForm d (rotor d P) t)
    (hw : ∀ t, traceForm d R t=b t*traceForm d (rotor d P) t) :
    energy d Q+energy d R ≤ energy d (rotor d P) := by
  obtain ⟨hf,hd⟩ := contact_count hm.1 hm.2.1 hn
  let S := hf.toFinset
  have he (t) : t∈S ↔ t∈contacts d P := hf.mem_toFinset
  have hc : S.card≤d+1 := by
    rw [Set.ncard_eq_toFinset_card _ hf] at hd
    exact hd.trans (Nat.le_succ d)
  let V := rotor d (rotor d P)
  obtain ⟨H,hH,h₁⟩ := interpolate (S := S) (fun t ht => ((he t).mp ht).1)
    hc (fun t => (a t)^2*traceForm d V t/2)
  have h₂ := hm.rotating hq hH (fun t ht =>
    ⟨a,ha.continuousAt,Eventually.of_forall hv,h₁ t ((he t).mpr ht)⟩)
  let U := (1/2:ℝ) • V-H
  have hU : Form d U := (hm.1.rotor.rotor.scale _).sub hH
  have h₃ := hm.rotating hr hU (by
    intro t ht
    refine ⟨b,hb.continuousAt,Eventually.of_forall hw,?_⟩
    change traceForm d ((1/2:ℝ) • V-H) t=b t^2*traceForm d V t/2
    rw [trace_sub,trace_scale,h₁ t ((he t).mpr ht)]
    linarith only [congrArg (fun z : ℝ => z*traceForm d V t) (h t)])
  unfold U V at h₃
  rw [pair_sub_right,pair_scale_right,rotation_energy hm.1] at h₃
  linarith only [h₂,h₃]

theorem quadratic_pair {n : ℕ} {D : ℝ[X]} (hD : Form n D) (A B : ℝ[X])
    (ha : Form 1 A) (hb : Form 1 B) (t : ℝ) :
    traceForm (n+2) ((A^2+B^2)*D) t =
      (traceForm 1 A t^2+traceForm 1 B t^2)*traceForm n D t ∧
    traceForm (n+2) ((A^2-B^2)*D) t =
      (traceForm 1 A t^2-traceForm 1 B t^2)*traceForm n D t ∧
    traceForm (n+2) ((2:ℝ) • (A*B*D)) t =
      2*(traceForm 1 A t*traceForm 1 B t)*traceForm n D t := by
  have ha' : Form 2 (A^2) := by rw [sq];exact ha.mul ha
  have hb' : Form 2 (B^2) := by rw [sq];exact hb.mul hb
  have h₁ : traceForm 2 (A^2) t = traceForm 1 A t^2 := by rw [sq,sq,trace_mul ha ha]
  have h₂ : traceForm 2 (B^2) t = traceForm 1 B t^2 := by rw [sq,sq,trace_mul hb hb]
  rw [Nat.add_comm n,trace_mul (ha'.add hb') hD,trace_mul (ha'.sub hb') hD,
    trace_scale,trace_mul (ha.mul hb) hD,trace_mul ha hb,trace_add,trace_sub,h₁,h₂]
  exact ⟨rfl,rfl,by ring⟩

end
end StructureCompetition.BinaryForms
