module

public import StructureCompetition.PencilSelection.IndependentReduction

/-!
# Reduced pivot columns for actual real register spaces

SEVEN-FLAG.md §1. Work over the reals at the actual input
weights. Record one polynomial per pivot, with identity entries
on the other pivot rows. Degrees need not increase with time.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure GateRows (V : Reg) (D : Finset ℕ) (e : ℕ → ℝ[X]) : Prop where
  shape : ∀ p ∈ V, p ≠ 0 → p.natDegree ∈ D
  stored : ∀ i ∈ D, e i ∈ V
  bound : ∀ i ∈ D, (e i).natDegree ≤ i
  diagonal : ∀ i ∈ D, ∀ j ∈ D, (e i).coeff j = if i=j then 1 else 0

def rowProjection (D : Finset ℕ) (e : ℕ → ℝ[X]) (p : ℝ[X]) :=
  ∑ i ∈ D, C (p.coeff i)*e i

def rowRemainder (D : Finset ℕ) (e : ℕ → ℝ[X]) (p : ℝ[X]) :=
  p-rowProjection D e p

variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {i j : ℕ} {p : ℝ[X]}

theorem gate_initial : GateRows initial {0,1} (fun i => X^i) := by
  constructor
  · intro p hp _
    have hh := bounded_initial _ hp
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [pow_zero];exact initial_one
    rw [pow_one];exact initial_X
  · exact fun i _ => (natDegree_X_pow ..).le
  intro i _ j _
  simp only [coeff_X_pow,eq_comm]

theorem GateRows.top (h : GateRows V D e) (hi : i ∈ D) : (e i).coeff i = 1 := by
  rw [h.diagonal i hi i hi,ite_eq_left rfl]

theorem GateRows.degree (h : GateRows V D e) (hi : i ∈ D) : (e i).natDegree = i :=
  natDegree_eq_of_le_of_coeff_ne_zero (h.bound i hi) ((h.top hi).trans_ne one_ne_zero)

theorem GateRows.bounded (h : GateRows V D e) {m : ℕ} (hm : ∀ i ∈ D, i ≤ m) :
    bounded V m := by
  intro p hp
  by_cases hn : p = 0
  · simp [hn]
  exact hm _ (h.shape p hp hn)

theorem GateRows.proj_mem (h : GateRows V D e) (p : ℝ[X]) :
    rowProjection D e p ∈ V := V.sum_mem (fun i hi => mul_C_mem _ (h.stored i hi))

theorem GateRows.proj_degree (h : GateRows V D e) (p : ℝ[X]) :
    (rowProjection D e p).natDegree ≤ p.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  by_cases he : p.coeff i = 0
  · simp [he]
  exact (natDegree_C_mul_le ..).trans ((h.bound _ hi).trans (le_natDegree_of_ne_zero he))

theorem GateRows.rem_degree (h : GateRows V D e) (p : ℝ[X]) :
    (rowRemainder D e p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le ..).trans (max_le le_rfl (h.proj_degree p))

theorem GateRows.rem_zero (h : GateRows V D e) (p : ℝ[X]) (hj : j ∈ D) :
    (rowRemainder D e p).coeff j = 0 := by
  rw [rowRemainder,coeff_sub,sub_eq_zero,rowProjection,← lcoeff_apply,← lcoeff_apply,
    map_sum,Finset.sum_eq_single_of_mem j hj]
  · rw [lcoeff_apply,lcoeff_apply,coeff_C_mul,h.top hj,mul_one]
  intro i hi hn
  rw [lcoeff_apply,coeff_C_mul,h.diagonal _ hi _ hj,ite_eq_right hn,mul_zero]

theorem GateRows.reconstruct (h : GateRows V D e) (hp : p ∈ V) :
    rowProjection D e p = p := by
  apply Eq.symm
  rw [← sub_eq_zero]
  by_contra hn
  have hi := h.shape _ (V.sub_mem hp (h.proj_mem p)) hn
  exact leadingCoeff_ne_zero.mpr hn (by rw [← coeff_natDegree]; exact h.rem_zero p hi)

theorem GateRows.enter (h : GateRows V D e) (hp : p ∉ V) :
    rowRemainder D e p ≠ 0 ∧ (rowRemainder D e p).natDegree ∉ D := by
  have hn : rowRemainder D e p ≠ 0 := by
    intro he
    exact hp ((sub_eq_zero.mp he).symm ▸ h.proj_mem p)
  exact ⟨hn,fun hi => (leadingCoeff_ne_zero.mpr hn)
    (by rw [← coeff_natDegree];exact h.rem_zero p hi)⟩

end
end StructureCompetition.PencilSelection
