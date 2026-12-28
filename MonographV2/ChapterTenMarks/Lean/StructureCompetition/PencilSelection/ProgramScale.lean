module

public import StructureCompetition.PencilSelection.PlaneClosure

/-!
# Dilation of an entire program at any assigned weights

ONE-DIRECTION-SHARED.md §3. All assigned weights of a polynomial
give scalar multiples of one transformed readout. The same transformed
program suffices for every weight and every old output.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {U : Reg} {m : ℕ} {p : ℕ → ℝ[X]} {f : ℝ[X]} {r : ℝ}

theorem initial_dilate (r : ℝ) (m : ℕ) (hf : f ∈ initial) : dilate r m f ∈ initial := by
  obtain ⟨w,hw,b,rfl⟩ := mem_augment.mp hf
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw
  rw [smul_eq_C_mul,smul_eq_C_mul,dilate,add_comp,mul_comp,mul_comp,one_comp,X_comp,
    C_comp,C_comp]
  exact mul_C_mem _ (initial.add_mem (mul_C_mem _ initial_one)
    (mul_C_mem _ (mul_C_mem _ initial_X)))

theorem Program.dilated (h : Program initial m U) (r : ℝ) :
    ∃ V, Program initial m V ∧ ∀ n f, f ∈ U → dilate r n f ∈ V := by
  induction h with
  | start => exact ⟨initial,Program.start,fun n _ => initial_dilate r n⟩
  | @gate m S p q _ hp hq ih =>
    obtain ⟨V,hv,he⟩ := ih
    refine ⟨_,hv.gate (he 0 p hp) (he 0 q hq),fun n => ?_⟩
    exact scaled_column (he n) (Nat.zero_le n) (dilate_mul r 0 0 p q)

theorem CoeffLimit.dilate (hp : CoeffLimit p f) (r : ℝ) (m : ℕ) :
    CoeffLimit (fun n => PencilSelection.dilate r m (p n)) (PencilSelection.dilate r m f) := by
  intro k
  simp only [dilate_coeff_raw]
  exact ((hp k).mul_const _).const_mul _

theorem dilate_plane (hr : r ≠ 0) (P : Prefix) (A G : ℝ[X]) :
    ∀ f ∈ P.plane A G, dilate r 24 f ∈
      (scaledPrefix r P).plane (dilate r 24 A) (dilate r 20 G) :=
  scaled_column (scaled_column (scaled_V hr P (by decide)) (by decide : 20 ≤ 24) rfl)
    (le_refl 24) rfl

end
end StructureCompetition.PencilSelection
