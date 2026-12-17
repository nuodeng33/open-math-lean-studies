module

public import MAISO2LocalQuery

@[expose] public section

/-! Single-query local plans for both reflected shoulders in the
first positive-regret regime. They reuse the middle-phase estimator
with shape u = δ and centers ±(B−r(1+δ)). -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {r η ζ : ℝ}

theorem shoulder_params (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hl : δ < cut B) :
    ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ δ ≤ 1/3 ∧
      B = a+r*(1+δ) ∧ 2*δ*(1+a) = r*(1-δ^2) ∧ width B δ = 2*r := by
  let r := lowWidth B δ/2
  let a := B-r*(1+δ)
  have h1 := (lt_div_iff₀ (by positivity : 0 < B+2)).mp hl
  have h2 : 0 < r := by unfold r lowWidth;positivity
  have h3 : r*(1+δ)^2 = 2*(1+B)*δ := by
    unfold r lowWidth;field_simp;ring
  have h4 : 0 < a := by
    apply pos_of_mul_pos_left _ (by positivity : 0 ≤ 1+δ)
    unfold a;linarith
  refine ⟨r,a,h2,h4,?_,by unfold a;ring,?_,?_⟩
  · by_contra! h
    nlinarith
  · unfold a
    linarith
  · rw [width,if_pos hl.le];unfold r;ring

theorem shoulder_plan (hu : B < 1) (hd : 0 < δ) (hr : 0 < r)
    (hB : B = |t|+r*(1+δ)) (hD : 2*δ*(1+|t|) = r*(1-δ^2))
    {v : Batch} {F : ℝ → ℝ}
    (he : middle_output δ v F) (hv : v.b = 1-2*ζ) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (hη : 0 < η) :
    guarantees (fun π i y => (π,y) ∈ experiment (interval B) guess δ i ∧
      |coord y-t| ≤ r*(1+δ)) ζ v.size ((r+η)/2) := by
  obtain ⟨q,hq⟩ := probe_approx t hη
  let f := fun k => r*samples v F k+t
  have hf' (k : ℕ) : |f k-t| ≤ r/2 := by
    unfold f samples;rw [add_sub_cancel_right,abs_mul,abs_of_pos hr]
    linarith only [mul_le_mul_of_nonneg_left (he.1 (v.loc k)) hr.le]
  have hf (k : ℕ) : |f k| ≤ 1 := by
    linarith only [abs_sub_abs_le_abs_sub (f k) t,hf' k,hB,hu,hr,mul_pos hr hd]
  refine ⟨_,repeated ⟨(),q,()⟩ ζ (countReport f hf) v.size,?_⟩
  rintro π ⟨⟩ y ⟨hy,hx⟩
  have h1 : |coord y| ≤ 1 := (abs_le.mpr (show coord y ∈ Icc (-B) B from hy.1)).trans hu.le
  exact count_loss (a:=t) hf (fun k => (hf' k).trans (by linarith))
    (freq_unit hz π ⟨(),q,()⟩) (local_scaled hd hr hd.le hD he hv hy.2 hx q (hq _ h1))

#print axioms shoulder_params
#print axioms shoulder_plan

end
end MAIS.O2.Scalar
