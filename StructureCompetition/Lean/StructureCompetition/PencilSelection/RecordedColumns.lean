module

public import StructureCompetition.PencilSelection.RecordedScalars

/-!
# How much a new operand and the final readout cost

SEVEN-FLAG.md §1. A monic input with constant zero needs only
the positive old pivot rows strictly below its degree. A final
readout of degree forty-four needs no larger pivot rows.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def recordRows (s : Finset ℝ) (D : Finset ℕ) (p : ℝ[X]) :=
  s ∪ D.image p.coeff

def lowInputs (D : Finset ℕ) (a : ℕ) := D.filter (fun i => 0 < i ∧ i < a)

structure GateInput (V : Reg) (p : ℝ[X]) : Prop where
  mem : p ∈ V
  monic : p.Monic
  positive : 0 < p.natDegree
  vanishes : p.coeff 0 = 0

variable {s t : Finset ℝ} {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {p q : ℝ[X]}

theorem incl_record (s : Finset ℝ) (D : Finset ℕ) (p : ℝ[X]) :
    s ⊆ recordRows s D p := Finset.subset_union_left

theorem record_known (s : Finset ℝ) (p : ℝ[X]) {i : ℕ} (hi : i ∈ D) :
    p.coeff i ∈ scalars (recordRows s D p) :=
  scalar_recorded (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))

theorem record_size (s : Finset ℝ) (D : Finset ℕ) (p : ℝ[X]) :
    (recordRows s D p).card ≤ s.card+D.card :=
  (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)

theorem Recorded.mono (h : Recorded s D e) (hs : s ⊆ t) : Recorded t D e :=
  fun i hi => (h i hi).mono hs

theorem known_sum {ι : Type*} {v : ι → ℝ[X]} (A : Finset ι) (h : ∀ i ∈ A, Known s (v i)) :
    Known s (∑ i ∈ A, v i) := by
  intro j
  rw [← lcoeff_apply,map_sum]
  exact (scalars s).sum_mem (fun i hi => h i hi j)

theorem Recorded.project (hr : Recorded s D e) (hc : ∀ i ∈ D, p.coeff i ∈ scalars s) :
    Known s (rowProjection D e p) :=
  known_sum _ (fun i hi => (hr i hi).scale (hc i hi))

theorem Recorded.recover (hr : Recorded s D e) (h : GateRows V D e)
    (hp : p ∈ V) (hc : ∀ i ∈ D, p.coeff i ∈ scalars s) : Known s p :=
  h.reconstruct hp ▸ hr.project hc

theorem Recorded.operand (hr : Recorded s D e) (h : GateRows V D e) (hp : GateInput V p) :
    Known (recordRows s (lowInputs D p.natDegree) p) p := by
  apply (hr.mono (incl_record ..)).recover h hp.mem
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|hu
  · rw [hp.vanishes]
    exact (scalars _).zero_mem
  rcases lt_trichotomy i p.natDegree with ht|rfl|ht
  · exact record_known _ _ (Finset.mem_filter.mpr ⟨hi,hu,ht⟩)
  · rw [hp.monic.coeff_natDegree]
    exact (scalars _).one_mem
  rw [coeff_eq_zero_of_natDegree_lt ht]
  exact (scalars _).zero_mem

theorem Recorded.product (hr : Recorded s D e) (h : GateRows V D e)
    (hp : GateInput V p) (hq : GateInput V q) :
    ∃ t : Finset ℝ, s ⊆ t ∧ Known t (p*q) ∧
      t.card ≤ s.card+(lowInputs D p.natDegree).card+(lowInputs D q.natDegree).card := by
  let u := recordRows s (lowInputs D p.natDegree) p
  have hu : s ⊆ u := incl_record ..
  have ha : Known u p := hr.operand h hp
  have hb := (hr.mono hu).operand h hq
  refine ⟨_,hu.trans (incl_record ..),(ha.mono (incl_record ..)).mul hb,?_⟩
  exact (record_size ..).trans (Nat.add_le_add_right (record_size ..) _)

theorem Recorded.finish (hr : Recorded s D e) (h : GateRows V D e)
    (hp : p ∈ V) (hd : p.natDegree = 44)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 45 => p.coeff i.val)) :
    45 ≤ s.card+(D.filter (fun i => i ≤ 44)).card := by
  let A := D.filter (fun i => i ≤ 44)
  have he : Known (recordRows s A p) p := by
    refine (hr.mono (incl_record ..)).recover h hp ?_
    intro i hi
    rcases le_or_gt i 44 with hu|hu
    · exact record_known _ _ (Finset.mem_filter.mpr ⟨hi,hu⟩)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)]
    exact (scalars _).zero_mem
  exact (forty_five_parameters hi he).trans (record_size ..)

end
end StructureCompetition.PencilSelection
