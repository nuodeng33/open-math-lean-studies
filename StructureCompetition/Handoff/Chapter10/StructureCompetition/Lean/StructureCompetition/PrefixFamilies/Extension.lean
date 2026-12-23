module

public import StructureCompetition.PrefixFamilies.Program
public import StructureCompetition.PencilSelection.Gate

/-! PREFIX-CONTACT §§1–3. Arbitrary readouts and unrestricted subsequent products. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

def runs (θ : Parameters) (j : ℕ) (Y : ℝ[X]) :=
  ∃ V, Program (space θ) j V ∧ Y ∈ V

def attainable (Θ : Set Parameters) (j : ℕ) (Y : ℝ[X]) :=
  ∃ θ ∈ Θ, runs θ j Y

variable {θ : Parameters} {Y : ℝ[X]} {j k : ℕ} {V : Reg}

theorem runs.actual (h : runs θ j Y) : ∃ U, Program initial (4+j) U ∧ Y ∈ U := by
  obtain ⟨U,p,mem⟩ := h
  exact ⟨U,compose_program (program_space θ) p,mem⟩

theorem runs.pad (h : runs θ j Y) (le : j ≤ k) : runs θ k Y := by
  obtain ⟨U,p,mem⟩ := h
  refine ⟨U,?_,mem⟩
  induction le with
  | refl => exact p
  | step _ ih => exact program_pad ih

theorem runs_iff : runs θ k Y ↔ ∃ j ≤ k, ∃ U, Program (space θ) j U ∧ Y ∈ U := by
  refine ⟨fun h => ⟨k,le_rfl,h⟩,?_⟩
  rintro ⟨_,le,h⟩
  exact runs.pad h le

theorem runs_zero : runs θ 0 Y ↔ Y ∈ space θ := by
  refine ⟨?_,fun h => ⟨_,.start,h⟩⟩
  rintro ⟨_,p,h⟩
  cases p
  exact h

theorem runs_succ :
    runs θ (j+1) Y ↔ ∃ U, Program (space θ) j U ∧ oneProduct U Y := by
  constructor
  · rintro ⟨_,p,h⟩
    cases p with
    | gate s hx hy => exact ⟨_,s,gate_product (Program.start.gate hx hy) h⟩
  rintro ⟨U,p,x,hx,y,hy,h⟩
  exact ⟨_,p.gate hx hy,mem_augment.mpr ⟨_,h,1,by rw [one_smul,sub_add_cancel]⟩⟩

theorem runs_one : runs θ 1 Y ↔ oneProduct (space θ) Y := by
  rw [runs_succ]
  refine ⟨?_,fun h => ⟨_,.start,h⟩⟩
  rintro ⟨_,p,h⟩
  cases p
  exact h

theorem extension_bound (p : Program (space θ) j V) : bounded V (6*2^j) := by
  induction p with
  | start => simpa using space_bound θ
  | gate _ hx hy ih =>
    rw [pow_succ,←mul_assoc,mul_two]
    exact bounded_augment (bounded_mono ih (Nat.le_add_right _ _))
      (natDegree_mul_le.trans (Nat.add_le_add (ih _ hx) (ih _ hy)))

theorem runs.bound (h : runs θ j Y) : Y.natDegree ≤ 6*2^j := by
  obtain ⟨_,p,mem⟩ := h
  exact extension_bound p Y mem

end
end StructureCompetition.PrefixFamilies
