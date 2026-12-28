module

public import StructureCompetition.PencilSelection.LowDistinct

/-!
# Reciprocal data for every shift away from one root

PENCIL-SELECTION.md (2), with the four quantities of
TWO-MARK-PROJECTION.md (8) computed at the translated root.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Chart.shiftP (D : Chart) (P : Prefix) (τ z : ℝ) :=
  1 + (D.linear.p + 2*τ)*z + (D.fiber P τ).p*z^2

def Chart.shiftB (D : Chart) (P : Prefix) (τ z : ℝ) :=
  D.beta + z • (D.linear.b + (2*τ) • D.beta) + z^2 • (D.fiber P τ).b

def resMass (B : Pair) (z : ℝ) := crossTerm B / z

def resAlpha (P : Prefix) (B β : Pair) (z : ℝ) :=
  -(resMass B z) * wedge B P.displacement / wedge B β

def resNu (P : Prefix) (B β : Pair) (z : ℝ) :=
  -(resMass B z) * wedge β P.displacement / wedge B β

def resJ (P : Prefix) (B β : Pair) (z r : ℝ) :=
  resMass B z - P.h/2*z*(resNu P B β z)^2 + P.h*r*resAlpha P B β z

variable {D : Chart} {P : Prefix} {a τ : ℝ}

theorem shift_reciprocal (D : Chart) (P : Prefix) (τ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    D.shiftP P τ z = z^2 * (D.fiber P (τ+1/z)).p ∧
    D.shiftB P τ z = z^2 • (D.fiber P (τ+1/z)).b := by
  constructor
  · simp only [Chart.shiftP,Chart.fiber,combineRows,Chart.top]
    field_simp
    ring
  simp only [Chart.shiftB,Chart.fiber,combineRows,Chart.top,smul_add,smul_smul]
  rw [show z^2*(τ+1/z) = z^2*τ+z by field_simp,
    show z^2*(τ+1/z)^2 = z^2*τ^2+z*(2*τ)+1 by field_simp; ring]
  module

theorem GoodRoot.shift (h : GoodRoot D P a) (hd : a-τ ≠ 0) :
    D.shiftP P τ (a-τ)⁻¹ = 0 ∧
    (D.linear.p+2*τ) + 2*(D.fiber P τ).p*(a-τ)⁻¹ ≠ 0 ∧
    D.shiftB P τ (a-τ)⁻¹ = ((a-τ)⁻¹)^2 • (D.fiber P a).b := by
  obtain ⟨hp,hb⟩ := shift_reciprocal D P τ (inv_ne_zero hd)
  rw [one_div,inv_inv,add_sub_cancel,h.root,mul_zero] at hp
  rw [one_div,inv_inv,add_sub_cancel] at hb
  refine ⟨hp,?_,hb⟩
  have he : (D.fiber P τ).p = (τ-a)*(D.linear.p+τ+a) := by
    have hz := h.root
    simp only [Chart.fiber,combineRows,Chart.top] at hz ⊢
    linear_combination hz
  rw [he,show (D.linear.p+2*τ)+2*((τ-a)*(D.linear.p+τ+a))*(a-τ)⁻¹ =
    -(2*a+D.linear.p) by field_simp; ring]
  exact neg_ne_zero.mpr h.simple

lemma wedge_first_smul (x y : Pair) (r : ℝ) : wedge (r • x) y = r * wedge x y := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem GoodRoot.shift_det (h : GoodRoot D P a) (hd : a-τ ≠ 0) :
    wedge (D.shiftB P τ (a-τ)⁻¹) D.beta ≠ 0 := by
  rw [(h.shift hd).2.2]
  rw [wedge_first_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd)) h.det

theorem GoodRoot.shift_values (h : GoodRoot D P a) (hd : a-τ ≠ 0) :
    let z := (a-τ)⁻¹
    let B := D.shiftB P τ z
    resMass B z = D.mass P a / (a-τ)^3 ∧
    resAlpha P B D.beta z = D.alpha P a / (a-τ)^3 ∧
    resNu P B D.beta z = D.nu P a / (a-τ) ∧
    resJ P B D.beta z D.r = D.j P a / (a-τ)^3 := by
  dsimp only
  rw [(h.shift hd).2.2]
  have hm : resMass (((a-τ)⁻¹)^2 • (D.fiber P a).b) (a-τ)⁻¹ = D.mass P a / (a-τ)^3 := by
    simp only [resMass,Chart.mass,crossTerm,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
  have hc : wedge (D.fiber P a).b D.beta ≠ 0 := h.det
  have ha : resAlpha P (((a-τ)⁻¹)^2 • (D.fiber P a).b) D.beta (a-τ)⁻¹ =
      D.alpha P a / (a-τ)^3 := by
    rw [resAlpha,hm,wedge_first_smul,wedge_first_smul,Chart.alpha,Chart.det]
    field_simp
  have hn : resNu P (((a-τ)⁻¹)^2 • (D.fiber P a).b) D.beta (a-τ)⁻¹ =
      D.nu P a / (a-τ) := by
    rw [resNu,hm,wedge_first_smul,Chart.nu,Chart.det]
    field_simp
  refine ⟨hm,ha,hn,?_⟩
  rw [resJ,hm,hn,ha,Chart.j]
  field_simp

end
end StructureCompetition.PencilSelection
