module

public import StructureCompetition.CubicTransition.CriticalSplit

/-! Necessary bounds for the integer tests. The small enlargement avoids choosing optimizing subsequences. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {d k φ : ℕ → ℕ} {n u v N : ℕ} {s : Role}
variable {t α c a b x y z X G U V S K m w : ℝ}


noncomputable def enlargedGap (t α K G : ℝ) : ℝ := G + |t*α| * (G/K)

lemma enlargedGap_ge (t α : ℝ) (hK : 0 < K) (hG : 0 ≤ G) :
    G ≤ enlargedGap t α K G := le_add_of_nonneg_right (by positivity)

lemma objective_bound (ht : 1 ≤ t) (α : ℝ) (hs : S ∈ Icc (0:ℝ) G) :
    criticalObjective t α G S ≤ costBranch t α G := by
  have h := (criticalL_isGreatest ht α (hs.1.trans hs.2) (left_mem_Icc.mpr zero_le_one)).2
    (Set.mem_image_of_mem _ hs)
  simpa only [criticalL,(criticalM_endpoints ht).1,Real.one_rpow,div_one] using h

lemma costBranch_nonneg (ht : 1 ≤ t) (α : ℝ) (hG : 0 ≤ G) : 0 ≤ costBranch t α G := by
  simpa only [criticalObjective,zero_mul] using objective_bound ht α (left_mem_Icc.mpr hG)

lemma critical_sign_lower (ht : 1 ≤ t) (hK : 0 < K) (hζ : 0 ≤ 1+α/K)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hU : 0 < U) :
    (K+t*α)*(x+U/K) + t*c^(1/t)*(x*U^(-(1/t))) ≤
      K*((x+U/K)*criticalTerm t α c K U) := by
  have ht' : 0 < t := by linarith
  have h : 0 ≤ 1+criticalShift t α c U/K := by
    rw [criticalShift,add_div,← add_assoc]
    exact add_nonneg hζ (by positivity)
  have he := mul_le_mul_of_nonneg_left (increment_lower ht hK h)
    (by positivity : 0 ≤ x+U/K)
  have hh : 0 ≤ t*c^(1/t)*(U/K*U^(-(1/t))) := by positivity
  unfold increment at he
  unfold criticalTerm
  unfold criticalShift at he ⊢
  linarith only [he,hh]

lemma critical_upper_aux (ht : 1 ≤ t) (hK : 0 < K) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (hS : 0 < S) (hG : S ≤ G)
    (h : (K+t*α)*(1-(G-S)/K) +
      t*c^(1/t)*(m^(1+1/t)*S^(-(1/t))) ≤ K) :
    c*m^(t+1) ≤ costBranch t α (enlargedGap t α K G) := by
  refine (tangent_objective ht hc hm hS ?_).trans (objective_bound ht α
    ⟨hS.le,hG.trans (enlargedGap_ge t α hK (hS.le.trans hG))⟩)
  have hv : t*α*((G-S)/K) ≤ |t*α| * (G/K) :=
    mul_le_mul (le_abs_self _) (div_le_div_of_nonneg_right
      (sub_le_self _ hS.le) hK.le) (div_nonneg (sub_nonneg.mpr hG) hK.le) (abs_nonneg _)
  have hid : K*((G-S)/K) = G-S := mul_div_cancel₀ _ hK.ne'
  unfold enlargedGap
  linarith only [h,hv,hid]

lemma critical_one_upper (ht : 1 ≤ t) (hK : 0 < K) (hζ : 0 ≤ 1+α/K)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hU : 0 < U)
    (hG : U ≤ G) (he : x = 1-G/K)
    (h : (x+U/K)*criticalTerm t α c K U ≤ 1) :
    c*(x^criticalR t)^(t+1) ≤ costBranch t α (enlargedGap t α K G) := by
  apply critical_upper_aux ht hK hc (by positivity) hU hG
  rw [← Real.rpow_mul hx,criticalR_reciprocal ht,Real.rpow_one,
    show 1-(G-U)/K = x+U/K by rw [he]; ring]
  exact (critical_sign_lower ht hK hζ hc hx hU).trans (mul_le_of_le_one_right hK.le h)

lemma critical_pair_upper (ht : 1 ≤ t) (hK : 0 < K) (hζ : 0 ≤ 1+α/K)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hU : 0 < U) (hV : 0 < V)
    (hG : U+V ≤ G) (he : x+y = 1-G/K)
    (h : (x+U/K)*criticalTerm t α c K U + (y+V/K)*criticalTerm t α c K V ≤ 1) :
    c*(x^criticalR t + y^criticalR t)^(t+1) ≤ costBranch t α (enlargedGap t α K G) := by
  have ht' : 0 < t := by linarith
  apply critical_upper_aux ht hK hc (by positivity) (add_pos hU hV) hG
  have hw := mul_le_mul_of_nonneg_left (critical_weight_lower ht hx hy hU hV)
    (by positivity : 0 ≤ t*c^(1/t))
  have hl := critical_sign_lower ht hK hζ hc hx hU
  have hr := critical_sign_lower ht hK hζ hc hy hV
  have hh := mul_le_of_le_one_right hK.le h
  rw [show 1-(G-(U+V))/K = x+y+(U+V)/K by rw [he]; ring,add_div]
  linarith only [hl,hr,hw,hh]

end StructureCompetition.CubicTransition
