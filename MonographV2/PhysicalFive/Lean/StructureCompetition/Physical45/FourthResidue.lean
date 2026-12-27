module

public import StructureCompetition.Physical45.CorrectionRows

/-! The error after division by the quartic table is an explicit old readout. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}
variable {τ : D → ℝ} {w : D → Eleven} {t : ℝ[X]}

lemma table_error {a c d μ : ℝ} {u v : ℝ[X]} (h : Table u v a c d μ) (r : Eleven) :
    C (r 3*shiftSq r)*(C d*u+C μ*H u v r) + C (r 6*shiftU r)*v^4 +
        C (r 6*shiftSq r)*(C c*v^2+C d*v) =
      rows u v (residualX r c μ) (residualY r a μ) (residualZ r a μ) -
        (T u v r-H u v r*J u v r) := by
  rw [raw_residual,h.times_quartic r,h.fifth]
  simp only [rows,residualX,residualY,residualZ,map_mul,map_add,map_sub,map_neg]
  ring

theorem table_read (h : Early b S) (ht : Wire b S (fun _ => t)) (hτ : Continuous τ)
    (hh : Wire b S (fun x => H t (C (τ x)*X) (w x))) (hw : Continuous w)
    {a c d μ : D → ℝ} (hc : Continuous c) (hd : Continuous d) (hm : Continuous μ)
    (rule : ∀ x, Table t (C (τ x)*X) (a x) (c x) (d x) (μ x)) :
    Wire b S (fun x =>
      rows t (C (τ x)*X) (residualX (w x) (c x) (μ x))
        (residualY (w x) (a x) (μ x)) (residualZ (w x) (a x) (μ x)) -
        (T t (C (τ x)*X) (w x) - H t (C (τ x)*X) (w x)*J t (C (τ x)*X) (w x))) := by
  have h₁ : Continuous (fun x => w x 3*shiftSq (w x)) := by unfold shiftSq;fun_prop
  have h₂ : Continuous (fun x => w x 6*shiftU (w x)) := by unfold shiftU;fun_prop
  have h₃ : Continuous (fun x => w x 6*shiftSq (w x)) := by unfold shiftSq;fun_prop
  have f := ((ht.scale hd).add (hh.scale hm)).scale h₁
  have g := (h.power_four hτ).scale h₂
  have e := (((h.power hτ).scale hc).add ((h.input.scale hτ).scale hd)).scale h₃
  exact ((f.add g).add e).congr fun x => table_error (rule x) (w x)

end
end StructureCompetition.Physical45.Weights
