import ParitySingleReserve
import ParitySingleOrtho

/-! The only moving hinge on an actual one-limiting-tie tail contributes
an exact convex chord between the two true zero-logit gradients. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Real Finset Filter
open scoped Topology
attribute [local irreducible] live
set_option maxRecDepth 4096

theorem dot_add_right (X Y Z : Hidden) : dot X (Y+Z) = dot X Y+dot X Z := by
  rw [dot_swap X _,dot_add_left,dot_swap Y X,dot_swap Z X]

theorem dot_smul_right (r : ℝ) (X Y : Hidden) : dot X (r • Y) = r*dot X Y := by
  rw [dot_swap X _,dot_smul_left,dot_swap Y X]

theorem dot_head_gate (V : Hidden) (t : Site) : dot (headVec t) V = g V t := by
  unfold dot g gate x headVec
  dsimp only
  ring

theorem hidden_step_gradient (η : ℝ) (S : State) :
    u (update L eps η S) = u S + (η*a S) • gradient S (live L (u S)) := by
  rfl

theorem grad0_dot_live (S : State) : grad0 S = dot (gradient0 (live L (u S))) (u S) := by
  have hd := dir_eq_dot (live L (u S)) (u S)
  unfold Frozen.dir at hd
  have he : (∑ i : Site, if i ∈ live L (u S) then weight eps i*label i*g (u S) i else 0) =
      2*grad0 S := by
    rw [grad0,mul_sum]
    apply sum_congr rfl
    intro i _
    have hm : i ∈ live L (u S) ↔ 0 < g (u S) i := mem_live
    by_cases h : 0 < g (u S) i
    · simp only [if_pos (hm.mpr h),xlinear,max_eq_left h.le]; ring
    · simp only [if_neg (fun hh => h (hm.mp hh)),xlinear,max_eq_right (le_of_not_gt h),mul_zero]
  rw [he] at hd
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hd

theorem grad0_single_hinge (S : State) {F : Finset Site} {t : Site} (ht : t ∉ F)
    (hM : live L (u S) = if 0 < g (u S) t then insert t F else F) :
    grad0 S = dot (gradient0 F) (u S) + coeff0 t * max (g (u S) t) 0 := by
  rw [grad0_dot_live,hM]
  by_cases h : 0 < g (u S) t
  · rw [if_pos h,max_eq_left h.le,insert_grad ht,dot_add_left,dot_smul_left,dot_head_gate]
  · rw [if_neg h,max_eq_right (le_of_not_gt h),mul_zero,add_zero]

theorem hinge_chord (a b : ℝ) :
    ∃ l ∈ Set.Icc (0:ℝ) 1, max b 0-max a 0 = l*(b-a) := by
  rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [max_eq_right ha,max_eq_right hb,sub_self,zero_mul]⟩
  · by_cases h : a=b
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [h]⟩
    have H : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) h)
    exact ⟨b/(b-a),⟨div_nonneg hb H.le,(div_le_iff₀ H).mpr (by linarith)⟩,
      by rw [max_eq_left hb,max_eq_right ha,sub_zero,div_mul_cancel₀ _ H.ne']⟩
  · by_cases h : a=b
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [h]⟩
    have H : 0 < a-b := sub_pos.mpr (lt_of_le_of_ne (hb.trans ha) (Ne.symm h))
    refine ⟨a/(a-b),⟨div_nonneg ha H.le,(div_le_iff₀ H).mpr (by linarith)⟩,?_⟩
    rw [max_eq_right hb,max_eq_left ha]
    field_simp [H.ne'] <;> ring
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [max_eq_left ha,max_eq_left hb,one_mul]⟩

theorem true_chord {η : ℝ} {F : Finset Site} {t : Site} (ht : t ∉ F)
    {V W : State} (hw : W = update L eps η V)
    (hV : live L (u V) = if 0 < g (u V) t then insert t F else F)
    (hW : live L (u W) = if 0 < g (u W) t then insert t F else F) :
    ∃ l ∈ Set.Icc (0:ℝ) 1, grad0 W-grad0 V = η*a V *
      ((1-l)*dot (gradient0 F) (gradient V (live L (u V)))+
          l*dot (gradient0 (insert t F)) (gradient V (live L (u V)))) := by
  let H := gradient V (live L (u V))
  have hp : u W = u V + (η*a V) • H := by rw [hw]; exact hidden_step_gradient η V
  obtain ⟨l,hl,h⟩ := hinge_chord (g (u V) t) (g (u W) t)
  have ht' : g (u W) t-g (u V) t = η*a V * dot (headVec t) H := by
    rw [←dot_head_gate (u W) t,←dot_head_gate (u V) t,hp,dot_add_right,dot_smul_right]
    ring
  refine ⟨l,hl,?_⟩
  rw [grad0_single_hinge W ht hW,grad0_single_hinge V ht hV]
  rw [show dot (gradient0 F) (u W) = dot (gradient0 F) (u V)+
    η*a V * dot (gradient0 F) H by rw [hp,dot_add_right,dot_smul_right]]
  rw [insert_grad ht,dot_add_left,dot_smul_left]
  rw [ht'] at h
  change _ = η*a V*((1-l)*dot (gradient0 F) H+l*(dot (gradient0 F) H+coeff0 t*dot (headVec t) H))
  linear_combination coeff0 t*h

theorem dot_max_size (X Y : Hidden) :
    dot X Y ≤ max (size X) (size Y) := by
  have hh := add_le_add (le_max_left (size X) (size Y)) (le_max_right (size X) (size Y))
  unfold dot size at hh ⊢
  nlinarith only [hh,sq_nonneg (X.1-Y.1),sq_nonneg (X.2.1-Y.2.1),sq_nonneg (X.2.2-Y.2.2)]

theorem actual_chord_bound {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (hy : motion η Y)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (ht : g U t = 0) (huniq : ∀ j, j≠t → g U j≠0)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∃ d ≤ max (size (gradient0 (live L U)))
        (size (gradient0 (insert t (live L U))))+e,
      grad0 (Y (n+1))-grad0 (Y n) = η*a (Y n)*d := by
  let F := live L U
  let G := insert t F
  let K := max (size (gradient0 F)) (size (gradient0 G))
  have htF : t ∉ F := by change t ∉ live L U; rw [mem_live,ht]; exact lt_irrefl _
  have hD (I J : Finset Site) (hi : I=F ∨ I=G) (hj : J=F ∨ J=G) :
      ∀ᶠ n in atTop, dot (gradient0 I) (gradient (Y n) J) ≤ K+e := by
    have hcont : Continuous (dot (gradient0 I)) := by unfold dot; fun_prop
    have hlim := (hcont.tendsto _).comp (gradient_limit ha hu J)
    have hL : dot (gradient0 I) (gradient0 J) ≤ K := by
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        exact ((dot_max_size _ _).trans (by unfold K; simp [max_comm]))
    exact (hlim.eventually (gt_mem_nhds (show dot (gradient0 I) (gradient0 J)<K+e by linarith))).mono
      (fun _ h => h.le)
  have hM := eventual_mask_eq hu ht huniq
  have hM' := ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually hM
  filter_upwards [hM,hM',hD F F (.inl rfl) (.inl rfl),hD F G (.inl rfl) (.inr rfl),
    hD G F (.inr rfl) (.inl rfl),hD G G (.inr rfl) (.inr rfl)] with n hn hm hFF hFG hGF hGG
  obtain ⟨l,hl,h⟩ := true_chord htF (hy n) hn hm
  have h0 : dot (gradient0 F) (gradient (Y n) (live L (u (Y n)))) ≤ K+e := by
    rw [hn]; split <;> assumption
  have h1 : dot (gradient0 G) (gradient (Y n) (live L (u (Y n)))) ≤ K+e := by
    rw [hn]; split <;> assumption
  refine ⟨_,?_,h⟩
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hl.2),
    mul_le_mul_of_nonneg_left h1 hl.1]

theorem alternate_exact {Y : ℕ → State} {η d : ℝ} {n : ℕ}
    (hy : motion η Y) (ha0 : ∀ k, a (Y k) ≠ 0)
    (hp : 0 < a (Y (n+1)) ↔ ¬0 < a (Y n))
    (hq : 0 < a (Y (n+2)) ↔ ¬0 < a (Y (n+1)))
    (hd : grad0 (Y (n+1))-grad0 (Y n) = η*a (Y n)*d) :
    amplitude Y (n+2)+(2-curvature η (Y (n+1)))*amplitude Y (n+1) =
      (curvature η (Y n)-1+η^2*d)*amplitude Y n := by
  have eq (k : ℕ) : a (Y (k+1)) = (1-curvature η (Y k))*a (Y k) + η*grad0 (Y k) := by
    rw [hy k,secant_step]
  rcases lt_or_gt_of_ne (ha0 n) with h|h
  · have ht := hp.mpr h.not_gt
    have hu : a (Y (n+2)) < 0 := lt_of_le_of_ne (le_of_not_gt (by tauto)) (ha0 _)
    unfold amplitude
    rw [abs_of_neg h,abs_of_pos ht,abs_of_neg hu]
    linear_combination -eq (n+1)+eq n-η*hd
  · have ht : a (Y (n+1)) < 0 := lt_of_le_of_ne (le_of_not_gt (by tauto)) (ha0 _)
    have hu := hq.mpr ht.not_gt
    unfold amplitude
    rw [abs_of_pos h,abs_of_neg ht,abs_of_pos hu]
    linear_combination eq (n+1)-eq n+η*hd

theorem one_tie_reserve_envelope {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} {U : Hidden} {t : Site}
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (hql : η/2 < limitQ η U-1) (hqu : limitQ η U < 2)
    (ht : g U t = 0) (huniq : ∀ j, j≠t → g U j≠0)
    (hwide : η^2*max (size (gradient0 (live L U))) (size (gradient0 (insert t (live L U))))
      < 2*(2-limitQ η U)) :
    ∃ θ ∈ Set.Ioo (0:ℝ) 1, ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ j : ℕ, amplitude Y (n+j) ≤ C*θ^j*amplitude Y n := by
  let K := max (size (gradient0 (live L U))) (size (gradient0 (insert t (live L U))))
  let e := (2*(2-limitQ η U)-η^2*K)/(2*η^2)
  have hη2 : 0 < η^2 := pow_pos he 2
  have he0 : 0 < e := div_pos (sub_pos.mpr hwide) (by positivity)
  have hE : η^2*(K+e)<2*(2-limitQ η U) := by
    have hX : (2*η^2)*e = 2*(2-limitQ η U)-η^2*K := by
      unfold e; rw [mul_div_cancel₀ _ (by positivity : 2*η^2 ≠ 0)]
    nlinarith only [hwide,hX]
  obtain ⟨l,B,hl,hB,hs⟩ := physical_ratio_bound he he' hy ha0 ha hu hAlt hql hqu
  have hp n : 0 < amplitude Y n := abs_pos.mpr (ha0 n)
  have hB' : ∀ᶠ n in atTop, amplitude Y (n+1) ≤ B*amplitude Y n := by
    filter_upwards [hs] with n hn
    exact (div_le_iff₀ (hp n)).mp hn.2
  have hQ : Tendsto (fun n => curvature η (Y n)) atTop (𝓝 (2-(2-limitQ η U))) := by
    simpa only [sub_sub_cancel] using curvature_limit η ha hu
  refine reserve_envelope hp (by linarith) (by linarith) hQ hB hB' hE ?_
  have hm := ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually hAlt
  filter_upwards [actual_chord_bound hy ha hu ht huniq he0,hAlt,hm] with n hn hn0 hn1
  obtain ⟨d,hd,hd'⟩ := hn
  rw [alternate_exact hy ha0 hn0 hn1 hd']
  exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hd hη2.le]) (hp n).le

#print axioms true_chord
#print axioms actual_chord_bound
#print axioms one_tie_reserve_envelope

end MAIS.CoinLine.Parity.SingleTail
