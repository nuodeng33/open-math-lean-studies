module

public import StructureCompetition.PencilSelection.EndData

/-!
# Exact scaled equations at two positions

TWO-MARK-PROJECTION.md §§1–2. Before using any limiting argument,
derive equalities for the two finite marks and all three error
coordinates. The division conditions are local to each identity.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {E : Entry} {D : Chart} {P : Prefix} {x b y u v τ : ℝ}

lemma first_line (P : Prefix) (hp : E.p ≠ 0) (u : ℝ) :
    E.p • E.line P (u/E.p) =
      u • E.b-E.p • (E.z-E.w • P.displacement)-crossTerm E.b • P.displacement := by
  rw [Entry.line,smul_sub,smul_sub,smul_smul,mul_div_cancel₀ _ hp,smul_smul,
    Entry.gap,mul_sub,mul_div_cancel₀ _ hp]
  module

lemma first_height (P : Prefix) (hp : E.p ≠ 0) (u : ℝ) :
    E.p * E.height P (u/E.p) = crossTerm E.b-E.p*E.w-P.h/2*u^2 := by
  rw [Entry.height,Entry.gap]
  field_simp

lemma last_line (hh : P.h ≠ 0) (hp : 0 < (D.rev P y).p) (hy : y ≠ 0)
    {w : ℝ} (he : w*b = y) (v : ℝ) :
    (w*y) • (D.fiber P (1/y)).line P (D.r+b*v) =
      v • (D.rev P y).b+w • D.edgeLine P y := by
  have hv := reverse_line D P hh hp.ne' (b*v)
  rw [reverse_line_scale D P hy hp] at hv
  apply (smul_right_inj hy).mp
  rw [smul_smul,show y*(w*y)=w*y^2 by ring,← smul_smul,hv]
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    ← mul_assoc w b v,he,mul_comm w]

lemma last_height (hp : 0 < (D.rev P y).p) (hy : y ≠ 0)
    {w : ℝ} (he : w*b = y) (v : ℝ) :
    w*y * (D.fiber P (1/y)).height P (D.r+b*v) =
      w*D.edgeHeight P y - P.h/2*(D.rev P y).p*(2*D.r*v+b*v^2) := by
  have hv := reverse_height D P hp.ne' (b*v)
  rw [reverse_height_scale D P hy hp] at hv
  apply mul_left_cancel₀ hy
  rw [show ∀ z : ℝ, y*(w*y*z)=w*(y^2*z) by intros; ring,hv]
  linear_combination -(P.h/2*(D.rev P y).p*(2*D.r*v+b*v^2))*he

theorem scaled_lines (hd : x-τ ≠ 0) (hk : D.den P τ x b ≠ 0)
    (hdet : wedge (D.fiber P x).b (D.rev P (D.other P x b)).b ≠ 0) :
    D.den P τ x b • (D.firstScale P τ x b • (D.fiber P x).b -
      (D.fiber P x).p • ((D.fiber P x).z - (D.fiber P x).w • P.displacement) - D.mass P x • P.displacement) =
      (x-τ) • (D.lastScale P τ x b • (D.rev P (D.other P x b)).b +
        (D.fiber P x).p • D.edgeLine P (D.other P x b)) := by
  let U := (D.fiber P x).b
  let W := (D.rev P (D.other P x b)).b
  let z := D.rhs P τ x b
  have h₁ : D.firstScale P τ x b • U = z-cRight U W z • W :=
    eq_sub_of_add_eq (solve_pair hdet z)
  have h₂ : (x-τ)*D.lastScale P τ x b = -cRight U W z*D.den P τ x b := by
    rw [Chart.lastScale,mul_div_cancel₀ _ hd]
  have h₃ : D.den P τ x b*((D.fiber P x).p*(x-τ)/D.den P τ x b) =
      (D.fiber P x).p*(x-τ) := mul_div_cancel₀ _ hk
  change D.den P τ x b • (D.firstScale P τ x b • U - _ - _) =
    (x-τ) • (D.lastScale P τ x b • W + _)
  rw [h₁,smul_add (x-τ),smul_smul,h₂]
  unfold z Chart.rhs
  simp only
  rw [smul_sub,smul_sub,smul_sub,smul_add,smul_smul,h₃]
  module

end
end StructureCompetition.PencilSelection
