module

public import StructureCompetition.Physical45.SixRead

/-! Continuous low-row weights in the scaled basis, without division by the small scale. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}
variable {τ : D → ℝ} {w : D → Eleven} {t : ℝ[X]}
variable {d : D → Thirteen} {z : D → Marks45.Chart} {v : D → ℝ}

lemma Wire.sum {ι : Type} (s : Finset ι) {f : ι → D → ℝ[X]} (h : ∀ i ∈ s, Wire b S (f i)) :
    Wire b S (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => 0,continuous_const,fun _ => by simp [line]⟩
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

lemma Early.row (h : Early b S) (y : Center) (i : Fin 45) (hi : i ∈ low) :
    Wire b S (fun _ => Physical45.row y.t i) := by
  rcases (low_iff i).mp hi with he|he|he|he
  · simpa [Physical45.row,he] using h.unit
  · simpa [Physical45.row,he] using h.input
  · simpa [Physical45.row,he] using h.second
  simpa [Physical45.row,he,Center.t] using h.table y.a y.b y.c

abbrev DataBound := Ambient × ℝ × ℝ × ℝ × ℝ

def scaleAt (a : DataBound) := a.2.2.2.2

def coefficient (y : Center) (a : DataBound) (z : Marks45.Chart) (i : Fin 45) :=
  entry y.a y.b y.c i y.origin +
    scaleAt a ^ (i.val%4) * (a.1 i - outputForm.slot i (y.tableAt (scaleAt a)) z)

def correction (y : Center) (a : DataBound) (z : Marks45.Chart) :=
  ∑ i ∈ low, C (coefficient y a z i) * Physical45.row y.t i

lemma slot_continuous (p : Marks45.Formula) (i : ℕ) {s : D → TableEntries}
    (hs : Continuous s) (hz : Continuous z) :
    Continuous (fun x => p.slot i (s x) (z x)) := by
  unfold Formula.slot
  generalize p.coefficient i = f
  have h := (symbol_smooth f).continuous.comp (hs.prodMk hz)
  simp only [Function.comp_def] at h
  exact h

lemma coefficient_continuous (y : Center) {a : D → DataBound} (ha : Continuous a)
    (hz : Continuous z) (i : Fin 45) :
    Continuous (fun x => coefficient y (a x) (z x) i) := by
  have hs : Continuous (fun x => y.tableAt (scaleAt (a x))) := by
    unfold Center.tableAt physicalTable scaleAt
    fun_prop
  have ht : Continuous (fun x => outputForm.slot i (y.tableAt (scaleAt (a x))) (z x)) :=
    slot_continuous outputForm i hs hz
  have hk : Continuous (fun x => scaleAt (a x) ^ (i.val%4)) := ha.snd.snd.snd.snd.pow _
  have hm : Continuous (fun x => (a x).1 i) := (continuous_apply i).comp ha.fst
  exact continuous_const.add (hk.mul (hm.sub ht))

lemma Early.correct (h : Early b S) (y : Center) {a : D → DataBound}
    (ha : Continuous a) (hz : Continuous z) :
    Wire b S (fun x => correction y (a x) (z x)) :=
  Wire.sum low (f := fun i x => C (coefficient y (a x) (z x) i) * Physical45.row y.t i)
    fun i hi => (h.row y i hi).scale (coefficient_continuous y ha hz i)

end
end StructureCompetition.Physical45.Weights
