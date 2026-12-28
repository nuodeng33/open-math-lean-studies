module

public import StructureCompetition.PencilSelection.TenWeights

/-!
# Moving normal prefixes at any centered reference data

ONE-DIRECTION-SHARED.md §§1–2. Fix the coefficient pair of L.
When the old fourth-power direction is tilted, shift the quadratic
axis to keep its square old. The fourth register remains unrestricted.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def reference (P : Prefix) : Data := ⟨0,P.H,P.T⟩

def Data.axis (D : Data) := X^2+C (D.τ/2)*X

def Data.fourth (D : Data) (P : Prefix) := D.q+(C P.d*X^2+C P.e*X)

structure AlongPrefix (P : Prefix) (B : ℕ → Data) : Prop where
  tau : Tendsto (fun n => (B n).τ) atTop (𝓝 0)
  octic : CoeffLimit (fun n => (B n).h) P.H
  top : CoeffLimit (fun n => (B n).t) P.T
  valid : ∀ᶠ n in atTop, Valid (B n)

theorem reference_q (P : Prefix) : (reference P).q = X^4 := by
  simp [reference,Data.q,tilted]

theorem reference_e (P : Prefix) : (reference P).e = early := by
  change augment first (reference P).q = _
  rw [reference_q]

theorem reference_u (P : Prefix) : (reference P).u = P.U := by
  change augment (reference P).e P.H = _
  rw [reference_e]

theorem reference_v (P : Prefix) : (reference P).v = P.V := by
  change augment (reference P).u P.T = _
  rw [reference_u]

theorem reference_axis (P : Prefix) : (reference P).axis = X^2 := by
  simp [Data.axis,reference]

theorem reference_fourth (P : Prefix) : (reference P).fourth P = P.L := by
  rw [Data.fourth,reference_q]
  rfl

theorem reference_valid (P : Prefix) : Valid (reference P) := by
  obtain ⟨f,hf,g,hg,he⟩ := octic_product P
  rw [Valid,reference_e,reference_u]
  have hh := (early*early).add_mem (within_square early_one he) (mul_mem_mul hf hg)
  rw [sub_add_cancel] at hh
  exact ⟨hh,mul_mem_mul (H_mem P) (early_le_U P (L_mem P))⟩

theorem Data.axis_mem (D : Data) : D.axis ∈ D.e :=
  D.e.add_mem (D_S D) (mul_C_mem _ (D_X D))

theorem Data.fourth_mem (D : Data) (P : Prefix) : D.fourth P ∈ D.e :=
  D.e.add_mem (D_Q D) (D.e.add_mem (mul_C_mem _ (D_S D)) (mul_C_mem _ (D_X D)))

theorem Data.axis_square (D : Data) : D.axis*D.axis ∈ D.e := by
  convert D.e.add_mem (D_Q D) (mul_C_mem ((D.τ/2)^2) (D_S D)) using 1
  have hc : C (D.τ/2) + C (D.τ/2) = (C D.τ : ℝ[X]) := by
    rw [← map_add,add_halves]
  unfold Data.axis Data.q tilted
  rw [map_pow,← hc]
  ring

variable {P : Prefix} {B : ℕ → Data} {U : ℕ → Reg}

theorem NormalPrefix.along (h : NormalPrefix P U) :
    ∃ B, AlongPrefix P B ∧ U =ᶠ[atTop] (fun n => (B n).v) := by
  obtain ⟨τ,f,g,hτ,hf,hg,he⟩ := h
  exact ⟨fun n => ⟨τ n,f n,g n⟩,⟨hτ,hf,hg,he.mono fun _ h => ⟨h.1,h.2.1⟩⟩,
    he.mono fun _ h => h.2.2⟩

theorem reference_along (P : Prefix) : AlongPrefix P (fun _ => reference P) :=
  ⟨tendsto_const_nhds,limit_const _,limit_const _,Eventually.of_forall fun _ => reference_valid P⟩

end
end StructureCompetition.PencilSelection
