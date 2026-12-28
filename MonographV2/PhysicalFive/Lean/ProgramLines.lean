import StructureCompetition.Physical45.RawBound
import GaugeAnalytic

/-! An analytic program fixes both its multiplication order and a complete
vector of coefficients for each input line on the same open set. -/
namespace MF25.OrdinaryGauge.AnalyticProgram
open StructureCompetition Physical45 Physical45.Weights Marks45 Polynomial
open Set Filter Topology
open scoped Polynomial ContDiff
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 1250000


abbrev Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set Ambient)
    (f : Ambient → E) := ContDiffOn ℝ ω f U

def Wire {n : ℕ} (U : Set Ambient) (b : Ambient → ℝ) (S : Ambient → Bank n)
    (p : Ambient → ℝ[X]) :=
  ∃ w : Ambient → Fin n → ℝ, Smooth U w ∧
    ∀ x ∈ U, line (S x) (w x) = taylor (b x) (p x)

inductive Stage (U : Set Ambient) : {n : ℕ} → (Ambient → Bank n) → Prop
  | start : Stage U (fun _ => ![1,X])
  | pushLines {n : ℕ} {S : Ambient → Bank n} {T : Ambient → Bank (n+1)}
      (v w : Ambient → Fin n → ℝ) (hv : Smooth U v) (hw : Smooth U w)
      (prev : Stage U S)
      (step_eq : ∀ x ∈ U, T x = Fin.cons (line (S x) (v x)*line (S x) (w x)) (S x)) :
      Stage U T

def extend {n : ℕ} (S : Ambient → Bank n) (b : Ambient → ℝ) (p : Ambient → ℝ[X]) :
    Ambient → Bank (n+1) :=
  fun x => Fin.cons (taylor (b x) (p x)) (S x)

variable {U : Set Ambient} {n : ℕ} {S : Ambient → Bank n}
  {b : Ambient → ℝ} {p q : Ambient → ℝ[X]}

lemma Stage.push (hs : Stage U S) (hp : Wire U b S p) (hq : Wire U b S q) :
    Stage U (extend S b (fun x => p x*q x)) := by
  obtain ⟨v,hv,ev⟩ := hp
  obtain ⟨w,hw,ew⟩ := hq
  refine .pushLines v w hv hw hs ?_
  intro x hx
  rw [extend,taylor_mul,ev x hx,ew x hx]

lemma Wire.congr (h : Wire U b S p) (he : ∀ x ∈ U, p x = q x) : Wire U b S q :=
  by
    obtain ⟨w,hw,ew⟩ := h
    exact ⟨w,hw,fun x hx => by rw [← he x hx,ew x hx]⟩

lemma Wire.add (h : Wire U b S p) (g : Wire U b S q) :
    Wire U b S (fun x => p x+q x) := by
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨w,hw,ew⟩ := g
  refine ⟨_,hv.add hw,fun x hx => ?_⟩
  simp only [map_add,← ev x hx,← ew x hx,line,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma Wire.sub (h : Wire U b S p) (g : Wire U b S q) :
    Wire U b S (fun x => p x-q x) := by
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨w,hw,ew⟩ := g
  refine ⟨_,hv.sub hw,fun x hx => ?_⟩
  simp only [map_sub,← ev x hx,← ew x hx,line,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma Wire.scale (h : Wire U b S p) {a : Ambient → ℝ} (ha : Smooth U a) :
    Wire U b S (fun x => C (a x)*p x) := by
  obtain ⟨w,hw,ew⟩ := h
  refine ⟨fun x i => a x*w x i,contDiffOn_pi.mpr (fun i => ha.mul ((contDiffOn_pi.mp hw) i)),fun x hx => ?_⟩
  simp only [taylor_mul,taylor_C,← ew x hx,line,map_mul,mul_assoc,
    Finset.mul_sum]

lemma Wire.old (h : Wire U b S p) (q : Ambient → ℝ[X]) : Wire U b (extend S b q) p := by
  obtain ⟨w,hw,ew⟩ := h
  refine ⟨fun x => Fin.cons (0:ℝ) (w x),contDiffOn_pi.mpr fun i => ?_,fun x hx => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero];exact contDiffOn_const
    simp only [Fin.cons_succ]
    exact (contDiffOn_pi.mp hw) j
  simp only [line,extend,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,map_zero,zero_mul,zero_add]
  exact ew x hx

theorem fresh (U : Set Ambient) (S : Ambient → Bank n) (b : Ambient → ℝ) (p : Ambient → ℝ[X]) :
    Wire U b (extend S b p) p := by
  refine ⟨fun _ => Fin.cons (1:ℝ) (fun _ => 0),contDiffOn_const,fun x _ => ?_⟩
  simp [line,extend,Fin.sum_univ_succ]

#print axioms Stage.push
#print axioms Wire.scale
end
end MF25.OrdinaryGauge.AnalyticProgram
