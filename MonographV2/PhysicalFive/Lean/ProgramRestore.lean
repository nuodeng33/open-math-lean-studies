import ProgramBranch
import ProgramSixth

/-! Restore precisely the four slots left by the active equations, with
varying ordinary target and with the same secant as in the first six gates. -/
namespace MF25.OrdinaryGauge.AnalyticProgram
open StructureCompetition Physical45 Physical45.Weights Marks45 Polynomial
open Set Filter Topology
open scoped Polynomial ContDiff
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 1250000


variable {U : Set Ambient} {n : ℕ} {S : Ambient → Bank n}
  {b : Ambient → ℝ} {p q : Ambient → ℝ[X]}

variable {τ : ℝ} {z : Ambient → Marks45.Chart} {y : Center}

lemma Wire.sum {ι : Type} (s : Finset ι) {f : ι → Ambient → ℝ[X]} (h : ∀ i ∈ s, Wire U b S (f i)) :
    Wire U b S (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => 0,contDiffOn_const,fun _ _ => by simp [line]⟩
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

lemma Early.row (h : Early U b S) (y : Center) (i : Fin 45) (hi : i ∈ low) :
    Wire U b S (fun _ => Physical45.row y.t i) := by
  rcases (low_iff i).mp hi with he|he|he|he
  · simpa [Physical45.row,he] using h.unit
  · simpa [Physical45.row,he] using h.input
  · simpa [Physical45.row,he] using h.second
  simpa [Physical45.row,he,Center.t] using h.table y.a y.b y.c

def adjust (y : Center) (τ : ℝ) (Q : Ambient) (w : Marks45.Chart) : ℝ[X] :=
  reduced Q - output y.t (C τ*X) w

theorem four_slots (ht : τ ≠ 0) {Q : Ambient} (hp : Q 44 ≠ 0)
    {w : Marks45.Chart} (hf : Fitted y τ Q w) :
    adjust y τ Q w = ∑ i ∈ low,
      C (entry y.a y.b y.c i (adjust y τ Q w)) * Physical45.row y.t i := by
  have eq := hf.2
  rw [Center.tableAt,Marks45.model_physical _ _ _ ht] at eq
  have hd : Head 44 (output y.t (C τ*X) w) := (physical_inputs y.a y.b y.c τ).full w
  obtain ⟨bd,hi,lo⟩ := reduced_head Q hp
  have sub := top_difference bd hd.cap (hi.trans hd.first.symm) (lo.trans hd.zero.symm)
  have h : active y.a y.b y.c τ (adjust y τ Q w) = 0 := by
    rw [adjust,Center.t,active_sub,eq,sub_self]
  refine (active_kernel ht sub h).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [weightAt,scaled_eq,smul_smul,div_mul_cancel₀ _ (pow_ne_zero _ ht),smul_eq_C_mul]
  rfl

lemma smooth_slot (p : Marks45.Formula) (i : ℕ) (s : TableEntries) (hz : Smooth U z) :
    Smooth U (fun Q => p.slot i s (z Q)) := by
  unfold Formula.slot
  generalize p.coefficient i = f
  have h := (symbol_smooth f).comp_contDiffOn ((contDiffOn_const (c := s)).prodMk hz)
  simp only [Function.comp_def] at h
  exact h

lemma adjust_entry (hp : ∀ Q ∈ U, Q 44 ≠ 0) (hz : Smooth U z) (y : Center)
    (τ : ℝ) (i : Fin 45) :
    Smooth U (fun Q => entry y.a y.b y.c i (adjust y τ Q (z Q))) := by
  simp only [adjust,map_sub,Center.t,output_entry]
  have he : Smooth U (fun Q => entry y.a y.b y.c i (reduced Q)) :=
    fun Q hQ => (entry_regular y (hp Q hQ) i).contDiffAt.contDiffWithinAt
  have hc := smooth_slot outputForm i (physicalTable y.a y.b y.c τ) hz
  exact he.sub ((contDiffOn_const (c := τ^(i.val%4))).mul hc)

theorem Early.correct (h : Early U b S) (ht : τ ≠ 0) (hp : ∀ Q ∈ U, Q 44 ≠ 0)
    (hz : Smooth U z) (hf : ∀ Q ∈ U, Fitted y τ Q (z Q)) :
    Wire U b S (fun Q => adjust y τ Q (z Q)) := by
  have hh := Wire.sum low (f := fun i Q =>
      C (entry y.a y.b y.c i (adjust y τ Q (z Q))) * Physical45.row y.t i)
    fun i hi => (h.row y i hi).scale (adjust_entry hp hz y τ i)
  exact hh.congr fun Q hQ => (four_slots ht (hp Q hQ) (hf Q hQ)).symm

#print axioms Early.correct
end
end MF25.OrdinaryGauge.AnalyticProgram
