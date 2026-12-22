module

public import StructureCompetition.PencilSelection.AnalyticHead

/-!
# Analytic centers for the two operands at every position

PENCIL-SELECTION.md §3. Normalize the constant of a square
representative to zero. Its high square coefficients are fixed
by the chart because the old space has degree at most twelve.
Thus no regularity assumption on the original witnesses is needed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


structure IsCenter (P : Prefix) (F G : ℝ[X]) (D : Chart) (t : ℝ) (q : ℝ[X]) : Prop where
  form : ∃ f ∈ P.U, q = P.T+f
  zero : q.coeff 0 = 0
  eq : 4*q^2 - 4*(F+C t*G) - P.rows (D.fiber P t).rows ∈ P.V

variable {P : Prefix} {F G q : ℝ[X]} {D : Chart} {t : ℝ}

theorem Realizes.center (hr : Realizes P F G D) (t : ℝ) :
    ∃ q, IsCenter P F G D t q := by
  obtain ⟨f,hf,he⟩ := hr t
  let q := P.T+f
  let c := q.coeff 0
  have hc : C c ∈ P.U := by simpa using mul_C_mem c (early_le_U P early_one)
  have hq : q ∈ P.V := (twelve_input P hf).1
  refine ⟨q-C c,⟨_,P.U.sub_mem hf hc,by dsimp [q]; ring⟩,?_,?_⟩
  · simp [c]
  convert P.V.add_mem he
    (P.V.sub_mem (mul_C_mem (4*c) (U_le_V P hc)) (mul_C_mem (8*c) hq)) using 1
  simp only [map_mul,map_ofNat,q]
  ring

theorem IsCenter.twelve (h : IsCenter P F G D t q) : monicTwelve q := by
  obtain ⟨f,hf,rfl⟩ := h.form
  exact (twelve_input P hf).2

theorem IsCenter.high (h : IsCenter P F G D t q) {n : ℕ} (hn : 12 < n) :
    (q^2).coeff n = (F+C t*G+C (1/4:ℝ)*P.rows (D.fiber P t).rows).coeff n := by
  have he := prefix_vanish h.eq hn
  rw [← show C (4:ℝ) = (4:ℝ[X]) by rw [map_ofNat],
    coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul] at he
  rw [coeff_add,coeff_C_mul]
  linarith

theorem Realizes.analytic_centers (hr : Realizes P F G D) :
    ∃ q : ℝ → ℝ[X], (∀ t, IsCenter P F G D t (q t)) ∧ ∀ t, AnalyticRows q t := by
  choose q hq using hr.center
  refine ⟨q,hq,fun t => analytic_monic (d := 12) ?_ ?_ ?_ ?_⟩
  · intro z
    rw [← (hq z).twelve.2,(hq z).twelve.1.coeff_natDegree]
  · exact fun z => (hq z).twelve.2.le
  · simp only [fun z => (hq z).zero]
    exact contDiffAt_const
  intro n hn
  simp only [fun z => (hq z).high hn]
  exact ((AnalyticRows.const F).add ((AnalyticRows.const G).scale contDiffAt_id) |>.add
    (((analytic_fiber D P contDiffAt_id).rows P).scale contDiffAt_const)) n

end
end StructureCompetition.PencilSelection
