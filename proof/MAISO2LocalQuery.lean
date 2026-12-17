module

public import MAISO2MiddleBudget

@[expose] public section

/-! Rational perturbation of an ideal critical query. Reproject its
scaled advantage on the physical interval; clipping weakens both
linear regret tests, and does not magnify the rounding error. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {r u η ζ : ℝ}

def probeVal (t : ℝ) (q : Fin 4 → ℝ) (x : ℝ) := (1+|t|)*(slope q*x+shift q)

theorem probe_approx (t : ℝ) (he : 0 < η) :
    ∃ q : tasks (Fin 4), ∀ x, |x| ≤ 1 → |x-t-probeVal t q.val x| ≤ η := by
  obtain ⟨p,hp,hs,ht⟩ := threshold_task t
  let e := fun q => |1-(1+|t|)*slope q| + |t+(1+|t|)*shift q|
  have h0 : e p = 0 := by
    have h1 : 0 < 1+|t| := by positivity
    unfold e;rw [hs,ht,mul_div_cancel₀ _ h1.ne',mul_div_cancel₀ _ h1.ne'];simp
  have hc : Continuous e := by unfold e slope shift;fun_prop
  obtain ⟨q,hq,hr,_,hu⟩ := rational_face hp (U:={q | e q < η})
    (hc.continuousAt (gt_mem_nhds (show e p < η by rw [h0];exact he)))
  refine ⟨⟨q,hq,hr⟩,?_⟩
  intro x hx
  change |x-t-probeVal t q x| ≤ η
  rw [show x-t-probeVal t q x = (1-(1+|t|)*slope q)*x-(t+(1+|t|)*shift q)
    by unfold probeVal;ring]
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hx) le_rfl).trans
    (show e q < η from hu).le

theorem clip_repair {B x y p d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hx : |x| ≤ B) (he : |x-y| ≤ η) (hp : p ∈ Icc (0:ℝ) 1)
    (hl : -(p*y) ≤ d) (hr : (1-p)*y ≤ d) :
    ∃ s : ℝ, |s| ≤ B ∧ |x-s| ≤ η ∧ -(p*s) ≤ d ∧ (1-p)*s ≤ d := by
  have hh := abs_le.mp he
  have hm := abs_le.mp hx
  by_cases h₁ : B < y
  · have hu := mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hp.2)
    refine ⟨B,(abs_of_nonneg hB).le,?_,?_,hu.trans hr⟩
    · rw [abs_le];constructor <;>linarith
    · exact (neg_nonpos.mpr (mul_nonneg hp.1 hB)).trans hd
  by_cases h₂ : y < -B
  · have hu := mul_le_mul_of_nonneg_left h₂.le hp.1
    refine ⟨-B,by rw [abs_neg];exact (abs_of_nonneg hB).le,?_,by linarith,?_⟩
    · rw [abs_le];constructor <;>linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) (by linarith)).trans hd
  exact ⟨y,abs_le.mpr ⟨le_of_not_gt h₂,le_of_not_gt h₁⟩,he,hl,hr⟩

#print axioms probe_approx
#print axioms clip_repair

theorem local_scaled (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ δ)
    (hD : 2*δ*(1+|t|) = r*(1-u^2)) {v : Batch} {F : ℝ → ℝ}
    (he : middle_output u v F) (hv : v.b = 1-2*ζ)
    {π : Policy Trial} {y : Theta} (hy : legal guess δ π () y)
    (hx : |coord y-t| ≤ r*(1+u)) (q : tasks (Fin 4))
    (hq : |coord y-t-probeVal t q.val (coord y)| ≤ η) :
    |coord y - avgCount (freqAt ζ π ⟨(),q,()⟩) v.size
      (fun k => r*samples v F k+t)| ≤ r+η := by
  let p := responses π () q ()
  have hp : p ∈ Icc (0:ℝ) 1 := (π ⟨(),q,()⟩).property
  let z := 2*p-1
  have hz : |z| ≤ 1 := by
    rw [abs_le];unfold z;constructor <;>linarith [hp.1,hp.2]
  have hy' := hy () q
  rw [one_regret,scalarRegret] at hy'
  let d := slope q.val * coord y + shift q.val
  change max 0 d-p*d ≤ δ at hy'
  have hl : -(p*d) ≤ δ := by linarith [le_max_left (0:ℝ) d]
  have hr' : (1-p)*d ≤ δ := by linarith [le_max_right (0:ℝ) d]
  have ht : 0 ≤ 1+|t| := by positivity
  obtain ⟨s,hs,hx',h1,h2⟩ := clip_repair (by positivity) (mul_nonneg hd ht) hx hq hp
    (by change -(p*((1+|t|)*d)) ≤ _;linarith only [mul_le_mul_of_nonneg_right hl ht])
    (by change (1-p)*((1+|t|)*d) ≤ _;linarith only [mul_le_mul_of_nonneg_right hr' ht])
  have hs' : |s/r| ≤ 1+u := by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm];exact hs
  have hc : -(1+z)*(s/r) ≤ 1-u^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hr]; unfold z;linarith only [h1,hD]
  have hc' : (1-z)*(s/r) ≤ 1-u^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hr]; unfold z;linarith only [h2,hD]
  have hem : |s - r*runMean v F z| ≤ r := by
    rw [show s - r*runMean v F z = r*(s/r-runMean v F z) by
      rw [mul_sub,mul_div_cancel₀ _ hr.ne'],abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (he.2 z hz _ hs' hc hc')
  have hcoin : freqAt ζ π ⟨(),q,()⟩ = coinAt v.b z := by
    unfold z coinAt freqAt p responses; rw [hv];ring
  rw [hcoin,avg_linear]
  change |coord y-(r*runMean v F z+t)| ≤ r+η
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hem).1,(abs_le.mp hem).2,(abs_le.mp hx').1,(abs_le.mp hx').2]

#print axioms local_scaled

end
end MAIS.O2.Scalar
