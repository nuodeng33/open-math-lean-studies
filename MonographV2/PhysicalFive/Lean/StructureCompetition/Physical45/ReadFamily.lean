module

public import StructureCompetition.Physical45.RawBound

/-! Continuous readout coefficients, with the final input translation already applied. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}

def Wire (b : D → ℝ) (S : D → Bank n) (p : D → ℝ[X]) :=
  ∃ w : D → Fin n → ℝ, Continuous w ∧ ∀ x, line (S x) (w x) = taylor (b x) (p x)

def Stage (S : D → Bank n) := ∃ B : ℝ, ∀ x, Built B n (S x)

def extend (S : D → Bank n) (b : D → ℝ) (p : D → ℝ[X]) : D → Bank (n+1) :=
  fun x => Fin.cons (taylor (b x) (p x)) (S x)

lemma Wire.congr (h : Wire b S p) (he : ∀ x, p x = q x) : Wire b S q :=
  funext he ▸ h

lemma Wire.add (h : Wire b S p) (g : Wire b S q) :
    Wire b S (fun x => p x+q x) := by
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨w,hw,ew⟩ := g
  refine ⟨_,hv.add hw,fun x => ?_⟩
  simp only [map_add,← ev x,← ew x,line,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma Wire.sub (h : Wire b S p) (g : Wire b S q) :
    Wire b S (fun x => p x-q x) := by
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨w,hw,ew⟩ := g
  refine ⟨_,hv.sub hw,fun x => ?_⟩
  simp only [map_sub,← ev x,← ew x,line,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma Wire.scale (h : Wire b S p) {a : D → ℝ} (ha : Continuous a) :
    Wire b S (fun x => C (a x)*p x) := by
  obtain ⟨w,hw,ew⟩ := h
  refine ⟨fun x i => a x*w x i,continuous_pi (fun i => ha.mul ((continuous_apply i).comp hw)),fun x => ?_⟩
  simp only [taylor_mul,taylor_C,← ew x,line,map_mul,mul_assoc,
    Finset.mul_sum]

lemma Wire.old (h : Wire b S p) (q : D → ℝ[X]) : Wire b (extend S b q) p := by
  obtain ⟨w,hw,ew⟩ := h
  refine ⟨fun x => Fin.cons (0:ℝ) (w x),continuous_pi fun i => ?_,fun x => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero];exact continuous_const
    simp only [Fin.cons_succ]
    exact (continuous_apply j).comp hw
  simp only [line,extend,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,map_zero,zero_mul,zero_add]
  exact ew x

theorem fresh (S : D → Bank n) (b : D → ℝ) (p : D → ℝ[X]) :
    Wire b (extend S b p) p := by
  refine ⟨fun _ => Fin.cons (1:ℝ) (fun _ => 0),continuous_const,fun x => ?_⟩
  simp [line,extend,Fin.sum_univ_succ]

end
end StructureCompetition.Physical45.Weights
