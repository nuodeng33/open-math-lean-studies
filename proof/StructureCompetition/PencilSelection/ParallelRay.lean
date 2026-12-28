module

public import StructureCompetition.PencilSelection.Midpoint

/-!
# The nonzero error direction at the parallel end

PARALLEL-REPAIR.md (7). With half square coordinates, the vector
called d there is twice the two-vector beta of the chart.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Chart.parallelVector (D : Chart) (P : Prefix) :=
  P.low ((D.lam P-D.r)*(2*D.beta.1-(D.lam P+D.r)*P.u))
    ((D.lam P-D.r)*(2*D.beta.2-(D.lam P+D.r)*P.v))
    (-(D.lam P-D.r)*P.h*(D.lam P+D.r))

variable {D : Chart} {P : Prefix} {m : ℝ}

theorem parallel_formula (D : Chart) (P : Prefix) (hh : P.h ≠ 0) :
    C (-4:ℝ) * (D.top P).error P (D.lam P) = D.parallelVector P := by
  rw [error_formula _ hh,Chart.parallelVector]
  have he (x y z t : ℝ) : C t * P.low x y z = P.low (t*x) (t*y) (t*z) := by
    simp only [Prefix.low,map_mul]
    ring
  rw [he]
  simp only [Chart.top,Prefix.drops,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,div_one]
  congr 1 <;> ring

theorem GoodInfinity.beta_ne (h : GoodInfinity D P) : D.beta ≠ 0 := by
  intro hz
  have hc := h.det
  simp [hz,wedge] at hc

theorem GoodInfinity.parallel_nonzero (h : GoodInfinity D P) (hh : P.h ≠ 0) :
    D.parallelVector P ∉ P.V := by
  intro he
  rw [← parallel_formula D P hh,Entry.error,← correct_scale] at he
  have hz := (correct_zero he).1
  have hl := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have h₁ : (D.top P).gap = P.h/2*D.r^2 := by
    simp only [Entry.gap,Chart.top,div_one]
    ring
  rw [Entry.line,h₁] at hl
  have ht : (D.lam P-D.r) • D.beta = 0 := by
    rw [← hl]
    simp only [Chart.top,← displacement_mul P hh]
    module
  exact h.beta_ne ((smul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr h.ne))

theorem correct_cont (P : Prefix) {l : Pair → Pair} {w : Pair → ℝ} {z : Pair}
    (hl : ContinuousAt l z) (hw : ContinuousAt w z) (j : ℕ) :
    ContinuousAt (fun x => (correct P (l x) (w x)).coeff j) z := by
  simp only [correct,Prefix.low,coeff_add,coeff_C_mul]
  fun_prop

theorem EntryContinuous.error (P : Prefix) {E : Pair → Entry} {u : Pair → ℝ} {z : Pair}
    (h : EntryContinuous E) (hp : (E z).p ≠ 0) (hu : ContinuousAt u z) (j : ℕ) :
    ContinuousAt (fun x => ((E x).error P (u x)).coeff j) z := by
  have hg : ContinuousAt (fun x => (E x).gap) z :=
    (((h.b.fst.mul h.b.snd).continuousAt).div h.p.continuousAt hp).sub h.w.continuousAt
  exact correct_cont P (((hu.smul h.b.continuousAt).sub h.z.continuousAt).sub
    (hg.smul continuousAt_const))
    (hg.sub ((continuousAt_const.mul h.p.continuousAt).mul (hu.pow 2))) j

theorem GoodInfinity.parallel_cont (h : GoodInfinity D P) (hh : P.h ≠ 0)
    (m : ℝ) (j : ℕ) :
    Tendsto (fun z : Pair => (C (-4:ℝ)* (D.atPlus P z.2 z.1).error P
      (D.sPlus P z.2 z.1)).coeff j) (𝓝 ((0:ℝ),m)) (𝓝 ((D.parallelVector P).coeff j)) := by
  have hg := h.initial m
  obtain ⟨hl,ht⟩ := hg.slopes_cont
  have hu : ContinuousAt (fun z : Pair => D.sPlus P z.2 z.1) ((0:ℝ),m) :=
    hl.add (continuous_fst.continuousAt.mul ht)
  have he := (plus_cont D P).error P hg.plus.ne' hu j
  rw [← parallel_formula D P hh]
  simp only [coeff_C_mul]
  have hc := he.tendsto.const_mul (-4:ℝ)
  simpa only [Chart.sPlus,zero_mul,add_zero,h.middle hh,Chart.atPlus,offset_zero,
    mean_zero] using hc

end
end StructureCompetition.PencilSelection
