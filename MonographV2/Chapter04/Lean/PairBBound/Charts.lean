module

public import PairBBound.Projection
public import PairBBound.Reciprocal

/-! PAIR-CHARTS. Homogeneity equates both finite and infinite tests with a single reciprocal chart. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB

variable {z : Data} {p q t : ℝ}

lemma wedge_scale (x y : Column) (a : ℝ) : wedge x (a • y) = |a| * wedge x y := by
  have he : minor x (a • y) = a • minor x y := by
    funext i j
    simp only [minor,Pi.smul_apply,smul_eq_mul];ring
  rw [wedge,wedge,he,norm_smul,Real.norm_eq_abs]

set_option maxHeartbeats 600000 in
lemma hom_scale (z : Data) (p t : ℝ) :
    hom z p (p*t) = p^3 • hom z 1 t := by
  funext i
  fin_cases i <;> simp [hom,tC,tJ,ta,tc,tf] <;> ring

lemma reciprocal_rank (z : Data) (p t : ℝ) :
    rankError z p (p*t) = |p|^3*rankError z 1 t := by
  rw [rankError,rankError,hom_scale,wedge_scale,abs_pow]

lemma cond_scale (hp : p ≠ 0) (h : cond z p q) :
    cond z 1 (q/p) := by
  obtain ⟨ha,hb⟩ := h
  constructor
  · field_simp;linarith only [ha]
  field_simp;linarith only [hb]

lemma cond_make (h : cond z 1 t) :
    z = make z t (z.1 2) (z.1 3) (z.2.1 0) (z.2.1 1) (PairB.x z 2) := by
  obtain ⟨ha,hb⟩ := h
  simp only [one_mul] at ha hb
  have h₁ : z.1 4 = -z.2.1 2*t := by linarith
  have h₂ : z.1 7 = -z.2.1 3*t := by linarith
  have he : PairB.x z 2 + z.2.1 3*t = z.2.1 2 := by simp [PairB.x,h₂]
  unfold make
  rw [he]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i;fin_cases i <;> simp [trial,h₁,h₂]
  funext i;fin_cases i <;> rfl

lemma make_cond (z : Data) (t u v c f x : ℝ) : cond (make z t u v c f x) 1 t := by
  constructor <;> simp [make,trial] <;> ring

lemma pass_reciprocal (h : cond z 1 t) (he : parallel (x z) (hom z 1 t)) : criterion z := by
  have hv : test z 1 t := ⟨h.1,h.2,he⟩
  by_cases ht : t = 0
  · subst t
    exact Or.inr ((test_zero one_ne_zero).mp hv)
  exact Or.inl ⟨t⁻¹,(test_finite ht).mp (by rwa [inv_mul_cancel₀ ht])⟩

end
end MultiplicationBudget.PairBBound
