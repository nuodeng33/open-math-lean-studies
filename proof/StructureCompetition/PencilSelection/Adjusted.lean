module

public import StructureCompetition.PencilSelection.Ray

/-!
# A regular expression for the normalized error

PENCIL-SELECTION.md (3). For a first original position x the
reciprocal quadratic at 1/(x-τ) equals p(x)/(x-τ)^2. This is
the inverse of the scale M of TWO-MARK-PROJECTION.md §5.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Chart.adjust (D : Chart) (P : Prefix) (τ x b : ℝ) :=
  C (x-τ)⁻¹ * (D.fiber P x).error P (D.nearSlope P τ x b)

def Chart.inverseScale (D : Chart) (P : Prefix) (τ x : ℝ) :=
  (D.fiber P x).p / (x-τ)^2

def Chart.scaledError (D : Chart) (P : Prefix) (τ x b : ℝ) :=
  let E := D.fiber P x
  let u := D.firstScale P τ x b
  C ((x-τ)^3)⁻¹ * correct P
    (u • E.b - E.p • (E.z-E.w • P.displacement) - D.mass P x • P.displacement)
    (D.mass P x-E.p*E.w-P.h/2*u^2)

variable {D : Chart} {P : Prefix} {a b τ x : ℝ} {F G : ℝ[X]}

theorem adjust_mem (D : Chart) (P : Prefix) (τ x b : ℝ) :
    D.adjust P τ x b ∈ P.D :=
  mul_C_mem _ (error_mem _ _ _)

theorem inverseScale_eq (D : Chart) (P : Prefix) (hd : x-τ ≠ 0) :
    D.inverseScale P τ x = D.shiftP P τ (x-τ)⁻¹ := by
  rw [Chart.inverseScale,(shift_reciprocal D P τ (inv_ne_zero hd)).1,one_div,
    inv_inv,add_sub_cancel,inv_pow,div_eq_mul_inv,mul_comm]

theorem EndGuard.adjusted (h : EndGuard D P τ x b) (hh : P.h ≠ 0)
    (he : D.remaining P τ x b = 0) (hr : Realizes P F G D) :
    mark P (F+C τ*G) (G+D.adjust P τ x b) (x-τ) ∧
    mark P (F+C τ*G) (G+D.adjust P τ x b) (1/D.other P x b-τ) := by
  have h₁ : C (x-τ)*D.adjust P τ x b = (D.fiber P x).error P (D.nearSlope P τ x b) := by
    rw [Chart.adjust,← mul_assoc,← map_mul,mul_inv_cancel₀ h.away,map_one,one_mul]
  have h₂ : C (1/D.other P x b-τ)*D.adjust P τ x b =
      (D.fiber P (1/D.other P x b)).error P (D.farSlope P τ x b) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero h.away h.second))
    rw [← h.equal_error hh he,← mul_assoc,← map_mul,
      show (x-τ)*D.other P x b*(1/D.other P x b-τ) = D.den P τ x b*(x-τ) by
        have hy := h.second
        unfold Chart.den
        field_simp,map_mul,mul_assoc,h₁]
  constructor
  · apply shifted_mark
    rw [h₁]
    exact repaired P hh h.first _ (hr x)
  apply shifted_mark
  rw [h₂]
  exact repaired P hh (reverse_positive D P h.second h.last) _ (hr _)

theorem EndGuard.adjust_scale (h : EndGuard D P τ x b) :
    C (D.inverseScale P τ x) * D.adjust P τ x b = D.scaledError P τ x b := by
  simp only [Chart.adjust,Chart.inverseScale,Entry.error,Chart.nearSlope,Chart.scaledError]
  rw [← mul_assoc,← map_mul,
    show (D.fiber P x).p/(x-τ)^2*(x-τ)⁻¹ = ((x-τ)^3)⁻¹*(D.fiber P x).p by
      rw [div_eq_mul_inv,← inv_pow,← inv_pow]
      ring,map_mul,mul_assoc,← correct_scale,first_line P h.first.ne',first_height P h.first.ne']
  rfl

theorem GoodRoot.scaled_at (h : GoodRoot D P a) (hd : a-τ ≠ 0) (b : ℝ) :
    D.scaledError P τ a b = D.ray P τ a := by
  have hd' : D.den P τ a b ≠ 0 := by rw [h.den_one]; exact one_ne_zero
  have hc : wedge (D.fiber P a).b (D.rev P (D.other P a b)).b ≠ 0 := by
    rw [h.other_zero,reverse_at_zero]
    exact h.det
  have he := scaled_lines hd hd' hc
  simp only [h.den_one,one_smul,h.other_zero,reverse_at_zero,h.root,zero_smul,
    add_zero,sub_zero,h.first,h.last,smul_smul,mul_div_cancel₀ _ hd,Chart.top] at he
  simp only [Chart.scaledError,h.root,h.first,zero_smul,zero_mul,sub_zero,he]
  rw [Chart.ray,← correct_scale,smul_smul,
    show ((a-τ)^3)⁻¹*D.alpha P a = D.weight P τ a by rw [Chart.weight,div_eq_mul_inv,mul_comm],
    show ((a-τ)^3)⁻¹*(D.mass P a-P.h/2*(D.nu P a)^2) =
      D.weight P τ a*(D.ratio P a-P.h*D.r) by
        have ha := h.alpha
        unfold Chart.weight Chart.ratio Chart.j
        field_simp
        ring]

end
end StructureCompetition.PencilSelection
