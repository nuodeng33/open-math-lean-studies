module

public import StructureCompetition.PencilSelection.EndScale

/-!
# From the scalar crossing to two real product positions

PENCIL-SELECTION.md §2. Equality of scaled low coordinates gives a
single polynomial adjustment of the lower factor and exact retention
of the shifted upper factor. Positions are finite before interpolation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {D : Chart} {τ x b R : ℝ} {F G e : ℝ[X]}

structure EndGuard (D : Chart) (P : Prefix) (τ x b : ℝ) : Prop where
  away : x-τ ≠ 0
  den : D.den P τ x b ≠ 0
  det : wedge (D.fiber P x).b (D.rev P (D.other P x b)).b ≠ 0
  first : 0 < (D.fiber P x).p
  last : 0 < (D.rev P (D.other P x b)).p
  second : D.other P x b ≠ 0

def Chart.nearSlope (D : Chart) (P : Prefix) (τ x b : ℝ) :=
  D.firstScale P τ x b / (D.fiber P x).p

def Chart.farSlope (D : Chart) (P : Prefix) (τ x b : ℝ) :=
  D.r+b*D.lastScale P τ x b

theorem EndGuard.equal_line (h : EndGuard D P τ x b) (hh : P.h ≠ 0) :
    D.den P τ x b • (D.fiber P x).line P (D.nearSlope P τ x b) =
      ((x-τ)*D.other P x b) • (D.fiber P (1/D.other P x b)).line P (D.farSlope P τ x b) := by
  have ht := scaled_lines h.away h.den h.det
  unfold Chart.mass at ht
  rw [← first_line P h.first.ne',
    ← last_line hh h.last h.second (show (D.fiber P x).p*b = D.other P x b from rfl)] at ht
  apply (smul_right_inj h.first.ne').mp
  rw [smul_smul,smul_smul,mul_comm _ (D.den _ _ _ _),← mul_assoc,mul_comm _ (x-τ),
    mul_assoc,← smul_smul,← smul_smul]
  exact ht

theorem EndGuard.equal_height (h : EndGuard D P τ x b) (he : D.remaining P τ x b = 0) :
    D.den P τ x b * (D.fiber P x).height P (D.nearSlope P τ x b) =
      (x-τ)*D.other P x b * (D.fiber P (1/D.other P x b)).height P (D.farSlope P τ x b) := by
  simp only [Chart.remaining,Chart.mass,sub_eq_zero] at he
  rw [← first_height P h.first.ne',
    ← last_height h.last h.second (show (D.fiber P x).p*b = D.other P x b from rfl)] at he
  apply mul_left_cancel₀ h.first.ne'
  rw [Chart.nearSlope,mul_left_comm,he]
  unfold Chart.farSlope
  ring

theorem EndGuard.equal_error (h : EndGuard D P τ x b) (hh : P.h ≠ 0)
    (he : D.remaining P τ x b = 0) :
    C (D.den P τ x b) * (D.fiber P x).error P (D.nearSlope P τ x b) =
      C ((x-τ)*D.other P x b) *
        (D.fiber P (1/D.other P x b)).error P (D.farSlope P τ x b) := by
  rw [Entry.error,Entry.error,← correct_scale,← correct_scale,h.equal_line hh,h.equal_height he]

theorem shifted_mark (h : mark P (F+C (x-τ)*e) G x) :
    mark P (F+C τ*G) (G+e) (x-τ) := by
  obtain ⟨f,hf,g,hg,ha,hb,he⟩ := h
  refine ⟨f,hf,g,hg,ha,hb,?_⟩
  rw [show F+C τ*G+C (x-τ)*(G+e) = F+C (x-τ)*e+C x*G by rw [map_sub]; ring]
  exact he

theorem EndGuard.complete (h : EndGuard D P τ x b) (hh : P.h ≠ 0)
    (he : D.remaining P τ x b = 0) (hr : Realizes P F G D)
    (hs : R < |x-1/D.other P x b|) (hn : 0 ≤ R) :
    ∃ e ∈ P.D, separated P (F+C τ*G) (G+e) R := by
  let p := (D.fiber P x).error P (D.nearSlope P τ x b)
  let e := C (x-τ)⁻¹ * p
  have h₁ : C (x-τ)*e = p := by
    rw [show e = C (x-τ)⁻¹*p from rfl,← mul_assoc,← map_mul,
      mul_inv_cancel₀ h.away,map_one,one_mul]
  have h₂ : C (1/D.other P x b-τ)*e =
      (D.fiber P (1/D.other P x b)).error P (D.farSlope P τ x b) := by
    have hz : C ((x-τ)*D.other P x b) ≠ (0:ℝ[X]) :=
      C_ne_zero.mpr (mul_ne_zero h.away h.second)
    apply mul_left_cancel₀ hz
    rw [← h.equal_error hh he,← mul_assoc,← map_mul,
      show (x-τ)*D.other P x b*(1/D.other P x b-τ) = D.den P τ x b*(x-τ) by
        have hy := h.second
        unfold Chart.den
        field_simp,map_mul,mul_assoc,h₁]
  have hd : x-τ ≠ 1/D.other P x b-τ := by
    apply sub_left_inj.ne.mpr
    exact sub_ne_zero.mp (abs_pos.mp (hn.trans_lt hs))
  refine ⟨e,mul_C_mem _ (error_mem P _ _),_,_,hd,by rwa [sub_sub_sub_cancel_right],?_,?_⟩
  · apply shifted_mark
    rw [h₁]
    exact repaired P hh h.first _ (hr x)
  apply shifted_mark
  rw [h₂]
  exact repaired P hh (reverse_positive D P h.second h.last) _ (hr _)

end
end StructureCompetition.PencilSelection
