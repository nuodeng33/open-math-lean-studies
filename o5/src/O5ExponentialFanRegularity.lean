module

public import O5ExponentialRegularity

@[expose] public section

/-! A single compact Lipschitz premise on the vanishing path supplies all
normalization regularity. A continuous finite quadratic energy selection
cannot create additional arc-length obligations at switches. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]

private theorem halfRay_diff_le (A : E →L[ℝ] E) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |ray A x/2-ray A y/2| ≤ ‖A‖*‖x-y‖ := by
  have hid : ray A x-ray A y = inner ℝ (A (x-y)) x + inner ℝ (A y) (x-y) := by
    simp only [ray,map_sub,inner_sub_left,inner_sub_right]
    ring
  have h1 := abs_real_inner_le_norm (A (x-y)) x
  have h2 := abs_real_inner_le_norm (A y) (x-y)
  rw [hx,mul_one] at h1
  have h2' : |inner ℝ (A y) (x-y)| ≤ ‖A‖*‖x-y‖ := h2.trans
    (mul_le_mul_of_nonneg_right ((A.le_opNorm y).trans_eq (by rw [hy,mul_one])) (norm_nonneg _))
  have hD : |ray A x-ray A y| ≤ 2*‖A‖*‖x-y‖ := by
    rw [hid]
    have h := (abs_add_le _ _).trans (add_le_add (h1.trans (A.le_opNorm (x-y))) h2')
    linarith only [h]
  rw [show ray A x/2-ray A y/2 = (ray A x-ray A y)/2 by ring, abs_div,
    abs_of_pos (zero_lt_two : (0:ℝ)<2)]
  linarith only [hD]

theorem finite_selected_energy_lipschitz {a c : ℝ} {L : ℝ≥0}
    (A : F → E →L[ℝ] E) (face : ℝ → F) (x : ℝ → E) (energy : ℝ → ℝ)
    (hac : a ≤ c) (hX : LipschitzOnWith L x (Icc a c))
    (hN : ∀ t ∈ Icc a c, ‖x t‖ = 1) (hE : ContinuousOn energy (Icc a c))
    (hsel : ∀ t ∈ Icc a c, energy t = ray (A (face t)) (x t)/2) :
    ∃ K : ℝ≥0, LipschitzOnWith K energy (Icc a c) := by
  classical
  let g (t : ℝ) : ℝ := projIcc a c hac t
  let G (t : ℝ) := x (g t)
  let f (i : F) (t : ℝ) := ray (A i) (G t)/2
  let K := Finset.univ.sup fun i : F => ‖A i‖₊
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (LipschitzWith.projIcc hac).dist_le_mul x y
  have hgMem (t : ℝ) : g t ∈ Icc a c := (projIcc a c hac t).2
  have hG : LipschitzWith L G := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have h := hg.dist_le_mul s t
    rw [NNReal.coe_one,one_mul] at h
    exact (hX.dist_le_mul _ (hgMem s) _ (hgMem t)).trans
      (mul_le_mul_of_nonneg_left h L.coe_nonneg)
  have hKL (i : F) : ‖A i‖ ≤ (K:ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun i => ‖A i‖₊) (Finset.mem_univ i)
  have hFL (i : F) : LipschitzWith (K*L) (f i) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have h0 := halfRay_diff_le (A i) (hN (g s) (hgMem s)) (hN (g t) (hgMem t))
    rw [← dist_eq_norm] at h0
    change dist (f i s) (f i t) ≤ _
    rw [Real.dist_eq]
    exact h0.trans (((mul_le_mul_of_nonneg_right (hKL i) (dist_nonneg)).trans
      (mul_le_mul_of_nonneg_left (hG.dist_le_mul s t) K.coe_nonneg)).trans_eq (by
        simp [NNReal.coe_mul,mul_assoc]))
  have hCont : Continuous (energy ∘ g) := hE.comp_continuous hg.continuous hgMem
  have hSelect (t : ℝ) : (energy ∘ g) t = f (face (g t)) t := hsel (g t) (hgMem t)
  have hLip := MAIS.SelectionRelativeFlow.lipschitz_finite_selection (face ∘ g) f
    (energy ∘ g) hCont hSelect hFL
  refine ⟨K*L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  have H := hLip.dist_le_mul s t
  simpa [g,projIcc_of_mem hac hs,projIcc_of_mem hac ht] using H

/-- Exponential correction is Lipschitz on every compact time interval. -/
theorem expCorrection_lipschitz_on_Icc (a c b M : ℝ) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t => M*(Real.exp (-b*t))^2) (Icc a c) := by
  let N : ℝ≥0 := ⟨2*M*b*(Real.exp (-b*a))^2, by positivity⟩
  have hD (t : ℝ) : HasDerivAt (fun t => M*(Real.exp (-b*t))^2)
      (-2*M*b*(Real.exp (-b*t))^2) t := by
    have hh := ((hasDerivAt_id t).const_mul (-b)).exp.pow 2
    exact ((hh.const_mul M).congr_deriv (by simp only [id_eq,mul_one]; ring))
  refine ⟨N,(convex_Icc a c).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t _ => (hD t).differentiableAt) ?_⟩
  intro t ht
  rw [(hD t).deriv]
  change ‖-2*M*b*(Real.exp (-b*t))^2‖ ≤ 2*M*b*(Real.exp (-b*a))^2
  rw [show -2*M*b*(Real.exp (-b*t))^2 = -(2*M*b*(Real.exp (-b*t))^2) by ring,
    norm_neg,Real.norm_of_nonneg (by positivity)]
  have he : Real.exp (-b*t) ≤ Real.exp (-b*a) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr hb.le))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (by positivity)

/-- On a tail a function with compact Lipschitz bounds has the local
Lipschitz property used by the a.e. integrating-factor theorem. -/
theorem locallyLipschitz_tail_from_compact {T : ℝ} {g : ℝ → ℝ}
    (h : ∀ c ≥ T, ∃ C : ℝ≥0, LipschitzOnWith C g (Icc T c)) :
    LocallyLipschitzOn (Ici T) g := by
  intro t ht
  obtain ⟨C,hC⟩ := h (t+1) (by linarith only [show T ≤ t from ht])
  refine ⟨C, Icc T (t+1),?_,hC⟩
  exact inter_mem (self_mem_nhdsWithin) (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)))

#print axioms finite_selected_energy_lipschitz
#print axioms expCorrection_lipschitz_on_Icc
end
end MAIS.O5ExponentialAngular
