import ParityOppositePairCone

/-! The pair-level inequalities are derived from the true logistic step.
Both pre-step masks agree by outward motion at an oriented positive
start. The chord into the next pair is allowed to cross the hinge. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Real Finset Filter
open scoped Topology
attribute [local irreducible] live
set_option maxRecDepth 4096

theorem pair_projection_error_limit {Y : ℕ → State} {U : Hidden}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    {B : ℝ} (hr : ∀ᶠ n in atTop, |rate Y n| ≤ B)
    (V : Hidden) (M : Finset Site) :
    Tendsto (fun n => dot V (pairGradError M (Y n) (Y (n+1)))) atTop (𝓝 0) := by
  have H : Continuous (dot V) := by unfold dot; fun_prop
  have H0 : Tendsto (fun n => dot V (gradient (Y n) M-gradient0 M)) atTop (𝓝 0) := by
    simpa only [dot_sub_right,sub_self] using ((H.tendsto _).comp (gradient_limit ha hu M)).sub_const
      (dot V (gradient0 M))
  have HS := bounded_mul_tends_zero hr (H0.comp ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id))
  have HH := H0.sub HS
  simpa only [pairGradError,dot_sub_right,dot_smul_right,rate,amplitude,Function.comp_apply,id_eq,sub_zero] using HH

theorem grad_proj_error_limit {Y : ℕ → State} {U : Hidden}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (M : Finset Site) :
    Tendsto (fun n => dot (gradient0 M) (gradient (Y n) M)-size (gradient0 M))
      atTop (𝓝 0) := by
  have H : Continuous (dot (gradient0 M)) := by unfold dot; fun_prop
  simpa only [dot_size,sub_self] using ((H.tendsto _).comp (gradient_limit ha hu M)).sub_const
    (size (gradient0 M))

theorem dot_min_size (X Y : Hidden) :
    -max (size X) (size Y) ≤ dot X Y := by
  have hh := add_le_add (le_max_left (size X) (size Y)) (le_max_right (size X) (size Y))
  unfold dot size at hh ⊢
  nlinarith only [hh,sq_nonneg (X.1+Y.1),sq_nonneg (X.2.1+Y.2.1),sq_nonneg (X.2.2+Y.2.2)]

theorem oriented_common_below {V : State} {F : Finset Site} {t : Site}
    (ht : t ∉ F) (hM : live L (u V)=if 0<g (u V) t then insert t F else F)
    (ho : label t*normal F t<0)
    (hi : 0<label t*normal (insert t F) t) :
    label t*dot (commonTangent F t) (u V) ≤ label t*grad0 V := by
  let T := headVec t
  let H := commonTangent F t
  have hT : 0 < size T := size_positive (headVec_ne_zero t)
  let r := dot (gradient0 F) T/size T
  have hF : gradient0 F=H+r • T := by unfold H commonTangent r T; rw [sub_add_cancel]
  have hG : gradient0 (insert t F)=H+(r+coeff0 t) • T := by
    rw [insert_grad ht,hF,add_smul,add_assoc]
  have h0 : label t*r < 0 := by
    unfold r
    rw [←mul_div_assoc,dot_grad]
    exact div_neg_of_neg_of_pos ho hT
  have heq : dot (gradient0 (insert t F)) T = (r+coeff0 t)*size T := by
    rw [hG,dot_add_left,dot_smul_left,dot_size]
    change dot (commonTangent F t) (headVec t)+(r+coeff0 t)*size T = _
    rw [tangent_orthogonal,zero_add]
  have h1 : 0 < label t*(r+coeff0 t) := by
    have hx := hi
    rw [←dot_grad] at hx
    change 0 < label t*dot (gradient0 (insert t F)) T at hx
    rw [heq,←mul_assoc] at hx
    exact pos_of_mul_pos_left hx hT.le
  rw [grad0_dot_live,hM]
  by_cases hp : 0<g (u V) t
  · rw [if_pos hp,hG,dot_add_left,dot_smul_left,dot_head_gate]
    nlinarith only [mul_pos h1 hp]
  · rw [if_neg hp,hF,dot_add_left,dot_smul_left,dot_head_gate]
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos h0.le (le_of_not_gt hp)]

theorem oriented_as_amplitude {t : Site} {V : State} (hb : 0 < signedRead t V) :
    a V = label t*|a V| := by
  have H : label t*a V = |a V| := by
    change signedRead t V = |a V|
    rw [←abs_signedRead t V,abs_of_pos hb]
  have hσ : label t^2=1 := by rw [←sq_abs,abs_label,one_pow]
  linear_combination label t*H-a V*hσ

theorem oriented_as_neg_amplitude {t : Site} {V : State} (hb : signedRead t V < 0) :
    a V = -(label t)*|a V| := by
  have H : label t*a V = -|a V| := by
    change signedRead t V = -|a V|
    rw [←abs_signedRead t V,abs_of_neg hb,neg_neg]
  have hσ : label t^2=1 := by rw [←sq_abs,abs_label,one_pow]
  linear_combination label t*H-a V*hσ

/-- Formula needed at a hinge crossing. The chord is genuinely between
the two actual states, not the pre-mask extended past the crossing. -/
theorem opposite_pair_drift {η σ Q : ℝ} (hσ : σ^2=1)
    {M F : Finset Site} {t : Site} {V W Z T : State}
    (hW : W=update L eps η V) (hZ : Z=update L eps η W) (hT : T=update L eps η Z)
    (hV : live L (u V)=M) (hw : live L (u W)=M)
    (hp : a V=σ*|a V|) (hn : a W=-σ*|a W|) (hp2 : a Z=σ*|a Z|)
    (hn3 : a T=-σ*|a T|) (ha : a V≠0)
    (hF : live L (u V)=if 0<g (u V) t then insert t F else F)
    (hG : live L (u Z)=if 0<g (u Z) t then insert t F else F)
    (ht : t ∉ F) :
    let κ := 2-Q
    let ell := η^2*size (gradient0 M)-2*κ
    let E := pairGradError M V W
    ∃ r ∈ Set.Icc (0:ℝ) 1,
      (|a Z|-|a T|) =
        (1+κ^2+η^2*dot (chordGrad F t r) (gradient0 M))*(|a V|-|a W|)+
        κ*ell*|a V|+
        κ*((curvature η V-Q)*|a V|+(curvature η W-Q)*|a W|+
          η^2*|a V| * (dot (gradient0 M) (gradient V M)-size (gradient0 M)))+
        (curvature η V-Q)*|a V|-(curvature η Z-Q)*|a Z|+
        η^2*|a V| * dot (chordGrad F t r) E := by
  dsimp only
  obtain ⟨r,hr,hch⟩ := general_hinge_chord ht V Z hF hG
  refine ⟨r,hr,?_⟩
  rw [exact_pair_hidden M hW hZ hV hw hp hn ha,dot_add_right,dot_smul_right,dot_smul_right] at hch
  have hA := exact_pair_amplitudes (Q:=Q) hσ hW hZ hV hw hp hn hp2
  have hD := scalar_pair_readouts hσ hW hp hn
  have hD' := scalar_pair_readouts hσ hT hp2 hn3
  dsimp only at hA
  linear_combination -hD+hD'+ (2-Q)*hA+η*σ*hch+
    (η^2*(|a V|-|a W|)*dot (chordGrad F t r) (gradient0 M)+
      η^2*|a V| * dot (chordGrad F t r) (pairGradError M V W))*hσ

#print axioms opposite_pair_drift
#print axioms oriented_common_below
#print axioms pair_projection_error_limit
end MAIS.CoinLine.Parity.SingleTail
