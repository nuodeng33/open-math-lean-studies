module

public import StructureCompetition.Physical45.ThirdRead

/-! The column correction has continuous weights whenever the fourth pivot is nonzero. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}
variable {τ : D → ℝ} {w : D → Eleven} {t : ℝ[X]}

lemma solve_continuous (hw : Continuous w) (hp : ∀ x, pivot (w x) ≠ 0)
    {u v z : D → ℝ} (hu : Continuous u) (hv : Continuous v) (hz : Continuous z) :
    Continuous (fun x => solveD (w x) (u x) (v x) (z x)) := by
  unfold solveD
  apply Continuous.div _ _ hp
  · unfold shiftSq shiftU
    fun_prop
  unfold pivot shiftSq shiftU
  fun_prop

theorem column_read (h : Early b S) (ht : Wire b S (fun _ => t)) (hτ : Continuous τ)
    (hh : Wire b S (fun x => H t (C (τ x)*X) (w x)))
    (hw : Continuous w) (hp : ∀ x, pivot (w x) ≠ 0)
    {u v z : D → ℝ} (hu : Continuous u) (hv : Continuous v) (hz : Continuous z) :
    ∃ R : D → ℝ[X], Wire b S R ∧ Wire b S (fun x =>
      R x * J t (C (τ x)*X) (w x) - rows t (C (τ x)*X) (u x) (v x) (z x)) := by
  let d := fun x => solveD (w x) (u x) (v x) (z x)
  let e := fun x => u x-(shiftU (w x)-w x 0)*d x
  let f := fun x => v x-(shiftSq (w x)-w x 3)*d x
  have hd : Continuous d := solve_continuous hw hp hu hv hz
  have he : Continuous e := by unfold e shiftU;fun_prop
  have hf : Continuous f := by unfold f shiftSq;fun_prop
  have heu : Continuous (fun x => shiftU (w x)*e x) := by unfold shiftU;fun_prop
  have hfs : Continuous (fun x => shiftSq (w x)*f x) := by unfold shiftSq;fun_prop
  refine ⟨fun x => adjust t (C (τ x)*X) (d x) (e x) (f x),
    ((ht.scale hd).add ((h.input.scale hτ).scale he)).add ((h.power hτ).scale hf),?_⟩
  refine (((hh.scale hd).add ((h.power hτ).scale heu)).add
    ((h.power_four hτ).scale hfs)).congr ?_
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := solve_rows (hp x) (u x) (v x) (z x)
  have id : ∀ (a b c : ℝ) (U : ℝ[X]) (r : Eleven),
      adjust t U a b c * J t U r -
        rows t U ((shiftU r-r 0)*a+b) ((shiftSq r-r 3)*a+c)
          (-r 6*a+shiftSq r*b+shiftU r*c) =
      C a*H t U r+C (shiftU r*b)*U^2+C (shiftSq r*c)*U^4 := by
    intros
    simp only [adjust,J,rows,H,map_mul,map_sub,map_add,map_neg]
    ring
  have hq := id (d x) (e x) (f x) (C (τ x)*X) (w x)
  unfold e f d at hq
  rw [h₁,h₂,h₃] at hq
  exact hq.symm

end
end StructureCompetition.Physical45.Weights
