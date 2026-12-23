module

public import StructureCompetition.Marks45.CubicHeads
public import StructureCompetition.Marks45.Programs

/-!
# The real factors and both automatic output rows

NIL-PHYSICAL-44.md §1. The head calculation is valid at arbitrary
values of the thirty-nine parameters. The guards enter only when the
same coefficients are realized by an ordinary seven-gate program.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {t U : ℝ[X]} {z : Chart}

theorem Inputs.lower (h : Inputs t U) (z : Chart) : Head 20 (G t U z) :=
  ((h.Pzero z).sub ((cap_const _ (h.Ptwo _)).trans (by decide))).sub
    ((cap_const _ (h.Pthree _)).trans (by decide))

theorem Inputs.upper (h : Inputs t U) (z : Chart) : Head 24 (F t U z) :=
  (((h.Pone z).add ((cap_const _ (h.Ptwo _)).trans (by decide))).add
    ((cap_const _ (h.Pthree _)).trans (by decide))).sub
    ((cap_const _ (h.lower _).cap).trans (by decide))

theorem Inputs.full (h : Inputs t U) (z : Chart) : Head 44 (output t U z) :=
  ((h.upper z).mul (h.lower z)).add ((h.free _).trans (by decide))

theorem Inputs.heads (h : Inputs t U) (z : Chart) :
    (G t U z).Monic ∧ (G t U z).natDegree = 20 ∧ (G t U z).coeff 19 = 0 ∧
    (F t U z).Monic ∧ (F t U z).natDegree = 24 ∧ (F t U z).coeff 23 = 0 ∧
    (output t U z).Monic ∧ (output t U z).natDegree = 44 ∧
    (output t U z).coeff 44 = 1 ∧ (output t U z).coeff 43 = 0 := by
  have a := h.lower z
  have b := h.upper z
  have c := h.full z
  exact ⟨a.monic,a.degree,a.zero,b.monic,b.degree,b.zero,c.monic,c.degree,c.first,c.zero⟩

theorem physical_output (a b c τ : ℝ) (z : Chart) :
    let t : ℝ[X] := X^4+C a*X^2+C b*X+C c
    let U : ℝ[X] := C τ*X
    Head 20 (G t U z) ∧ Head 24 (F t U z) ∧ Head 44 (output t U z) ∧
    (Strict z → ∃ R, Program initial 7 R ∧ early ≤ R ∧
      F t U z ∈ R ∧ G t U z ∈ R ∧ ∀ e ∈ early, output t U z+e ∈ R) := by
  have h := physical_inputs a b c τ
  exact ⟨h.lower z,h.upper z,h.full z,fun hs =>
    ⟨_,(physical_program a b c τ hs).1,early_le _ _ _,
      old_mem (new_mem _ _),old_mem (old_mem (new_mem _ _)),(physical_program a b c τ hs).2⟩⟩

end
end StructureCompetition.Marks45
