import ParitySingleChord

/-! Common projected reserve for the actual two masks: projecting away
from the tied feature removes every mask change from the leading
transverse response, including pairs that switch in their middle. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Real Filter Finset
open scoped Topology
attribute [local irreducible] live
set_option maxRecDepth 4096

def commonTangent (F : Finset Site) (t : Site) : Hidden :=
  gradient0 F - (dot (gradient0 F) (headVec t)/size (headVec t)) • headVec t

theorem headVec_ne_zero (t : Site) : headVec t ≠ 0 := by
  intro h
  have h0 := congrArg Prod.fst h
  simp [headVec] at h0

theorem tangent_orthogonal (F : Finset Site) (t : Site) :
    dot (commonTangent F t) (headVec t) = 0 := by
  unfold commonTangent
  rw [dot_sub_left,dot_smul_left,dot_size,
    div_mul_cancel₀ _ (size_positive (headVec_ne_zero t)).ne',sub_self]

theorem tangent_nonzero (F : Finset Site) (t : Site)
    (hn : ∀ s : ℝ, gradient0 F ≠ s • headVec t) : commonTangent F t ≠ 0 := by
  unfold commonTangent
  intro h
  exact hn _ (sub_eq_zero.mp h)

theorem tangent_dot_value (F : Finset Site) (t : Site) :
    dot (commonTangent F t) (gradient0 F) = size (commonTangent F t) := by
  let H := commonTangent F t
  have hd : gradient0 F = H+(dot (gradient0 F) (headVec t)/size (headVec t)) • headVec t := by
    unfold H commonTangent
    rw [sub_add_cancel]
  conv_lhs => rw [hd]
  rw [dot_add_right,dot_size,dot_smul_right,tangent_orthogonal,mul_zero,add_zero]

theorem tangent_dot_insert (F : Finset Site) (t : Site) (ht : t ∉ F) :
    dot (commonTangent F t) (gradient0 (insert t F)) = size (commonTangent F t) := by
  rw [insert_grad ht,dot_add_right,tangent_dot_value,dot_smul_right,tangent_orthogonal,mul_zero,add_zero]

def projectionBias (F : Finset Site) (t : Site) (V : State) : ℝ :=
  dot (commonTangent F t) (gradient V (live L (u V)))-size (commonTangent F t)

theorem projectionBias_limit {Y : ℕ → State} {U : Hidden} {t : Site}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (ht : g U t = 0) (huniq : ∀ j, j≠t → g U j≠0) :
    Tendsto (fun n => projectionBias (live L U) t (Y n)) atTop (𝓝 0) := by
  let F := live L U
  let G := insert t F
  let H := commonTangent F t
  have htF : t ∉ F := by change t ∉ live L U; rw [mem_live,ht]; exact lt_irrefl _
  have hcont : Continuous (dot H) := by unfold dot; fun_prop
  have hf := ((hcont.tendsto _).comp (gradient_limit ha hu F)).sub_const (size H)
  have hg := ((hcont.tendsto _).comp (gradient_limit ha hu G)).sub_const (size H)
  have he0 : dot H (gradient0 F)-size H = 0 := by unfold H; rw [tangent_dot_value,sub_self]
  have he1 : dot H (gradient0 G)-size H = 0 := by unfold G H; rw [tangent_dot_insert F t htF,sub_self]
  rw [he0] at hf
  rw [he1] at hg
  intro s hs
  change ∀ᶠ n in atTop, projectionBias (live L U) t (Y n) ∈ s
  filter_upwards [hf hs,hg hs,unique_tie_two_masks hu ht huniq] with n h0 h1 hm
  change dot H (gradient (Y n) (live L (u (Y n))))-size H ∈ s
  rcases hm with hm|hm
  · rw [hm]; exact h0
  · rw [hm]; exact h1

def projTheta (η κ : ℝ) (F : Finset Site) (t : Site) : ℝ :=
  κ/(κ^2+η^2*size (commonTangent F t))

def pairReserve (η κ σ : ℝ) (U : Hidden) (t : Site) (V : State) : ℝ :=
  let F := live L U
  let H := commonTangent F t
  |a V| - projTheta η κ F t * (κ*|a V|+η*σ*dot H (u V-U))

theorem dot_sub_right (X Y Z : Hidden) : dot X (Y-Z) = dot X Y-dot X Z := by
  rw [dot_swap X _,dot_sub_left,dot_swap Y X,dot_swap Z X]

theorem projected_pair_exact {η κ σ : ℝ} (hk : 0 < κ) (hσ : σ^2=1)
    (U : Hidden) (t : Site) {V W Z : State}
    (hW : W = update L eps η V) (hZ : Z = update L eps η W)
    (hV : a V = σ*|a V|) (hM : a W = -σ*|a W|) :
    let F := live L U
    let θ := projTheta η κ F t
    pairReserve η κ σ U t Z-pairReserve η κ σ U t V =
      (1-θ*κ)*(|a Z|-|a V|-κ*(|a V|-|a W|))-
        θ*η^2*(|a V| * projectionBias F t V-|a W| * projectionBias F t W) := by
  let F := live L U
  let H := commonTangent F t
  let θ := projTheta η κ F t
  have hp : 0 < κ^2+η^2*size H := by
    have hs : 0 ≤ size H := by unfold size;positivity
    exact add_pos_of_pos_of_nonneg (pow_pos hk _) (mul_nonneg (sq_nonneg _) hs)
  have he : (κ^2+η^2*size H)*θ = κ := by
    change (κ^2+η^2*size H)*(κ/(κ^2+η^2*size H))=κ
    field_simp [hp.ne']
  have hw : u W = u V + (η*a V) • gradient V (live L (u V)) := by
    rw [hW]; exact hidden_step_gradient η V
  have hz : u Z = u W + (η*a W) • gradient W (live L (u W)) := by
    rw [hZ]; exact hidden_step_gradient η W
  have hdot : dot H (u Z-U)-dot H (u V-U) =
      η*σ*(|a V| * dot H (gradient V (live L (u V)))-
        |a W| * dot H (gradient W (live L (u W)))) := by
    have h0 : dot H (u W) = dot H (u V)+η*a V*dot H (gradient V (live L (u V))) := by
      conv_lhs => rw [hw]
      rw [dot_add_right,dot_smul_right]
    have h1 : dot H (u Z) = dot H (u W)+η*a W*dot H (gradient W (live L (u W))) := by
      conv_lhs => rw [hz]
      rw [dot_add_right,dot_smul_right]
    rw [dot_sub_right,dot_sub_right]
    linear_combination h0+h1+η*dot H (gradient V (live L (u V)))*hV+
      η*dot H (gradient W (live L (u W)))*hM
  dsimp only [pairReserve,projectionBias]
  change _ = (1-θ*κ)*(|a Z|-|a V|-κ*(|a V|-|a W|)) -
      θ*η^2*(|a V| * (dot H (gradient V (live L (u V)))-size H)-
        |a W| * (dot H (gradient W (live L (u W)))-size H))
  linear_combination -θ*η*σ*hdot +
    (|a W|-|a V|)*he -
    θ*η^2*(|a V| * dot H (gradient V (live L (u V)))-
      |a W| * dot H (gradient W (live L (u W))))*hσ

def phaseOrientation (S : State) : ℝ := if 0 < a S then 1 else -1

theorem orientation_sq (S : State) : (phaseOrientation S)^2 = 1 := by
  unfold phaseOrientation
  split <;> norm_num

theorem oriented_to_abs (S : State) : a S = phaseOrientation S*|a S| := by
  unfold phaseOrientation
  split
  · rw [abs_of_pos ‹0<a S›,one_mul]
  · rw [abs_of_nonpos (le_of_not_gt ‹¬0<a S›),neg_one_mul,neg_neg]

def chordSlope (η : ℝ) (Y : ℕ → State) (n : ℕ) : ℝ :=
  (grad0 (Y (n+1))-grad0 (Y n))/(η*a (Y n))

theorem actual_projected_residual {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 < η) (hqu : limitQ η U < 2)
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0) (hAlt : Alternates Y) :
    let F := live L U
    let Q := limitQ η U
    let κ := 2-Q
    let θ := projTheta η κ F t
    let R n := pairReserve η κ (phaseOrientation (Y n)) U t (Y n)
    let B n := projectionBias F t (Y n)
    let J n := curvature η (Y n)-Q
    ∀ᶠ n in atTop, (R (n+2)-R n)/amplitude Y n -
      (1-θ*κ)*(η^2*chordSlope η Y n-2*κ) =
      (1-θ*κ)*(J n+rate Y n*J (n+1))-
        θ*η^2*(B n-rate Y n*B (n+1)) := by
  dsimp only
  let F := live L U
  let Q := limitQ η U
  let κ := 2-Q
  let θ := projTheta η κ F t
  let P := amplitude Y
  have hp (n : ℕ) : 0 < P n := abs_pos.mpr (ha0 n)
  have hm := ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually hAlt
  filter_upwards [hAlt,hm] with n hn hm
  have hp1 : phaseOrientation (Y (n+1)) = -(phaseOrientation (Y n)) := by
    unfold phaseOrientation
    by_cases h : 0 < a (Y n)
    · rw [if_pos h,if_neg (by tauto)]
    · rw [if_neg h,if_pos (hn.mpr h),neg_neg]
  have hp2 : phaseOrientation (Y (n+2)) = phaseOrientation (Y n) := by
    unfold phaseOrientation
    have h : 0 < a (Y (n+2)) ↔ 0 < a (Y n) := by tauto
    simp only [h]
  have hpair := projected_pair_exact (by unfold κ Q;linarith : 0 < κ)
    (orientation_sq (Y n)) U t (hy n) (hy (n+1))
    (oriented_to_abs (Y n)) (by rw [←hp1]; exact oriented_to_abs (Y (n+1)))
  have hch : grad0 (Y (n+1))-grad0 (Y n) = η*a (Y n)*chordSlope η Y n := by
    unfold chordSlope
    field_simp [he.ne',ha0 n]
  have heq := alternate_exact hy ha0 hn hm hch
  rw [hp2]
  dsimp only at hpair
  rw [hpair]
  change _ / P n - (1-θ*κ)*(η^2*chordSlope η Y n-2*κ) =
    (1-θ*κ)*((curvature η (Y n)-Q)+(P (n+1)/P n)*(curvature η (Y (n+1))-Q))-
    θ*η^2*(projectionBias F t (Y n)-(P (n+1)/P n)*projectionBias F t (Y (n+1)))
  change P (n+2)+(2-curvature η (Y (n+1)))*P (n+1) =
    (curvature η (Y n)-1+η^2*chordSlope η Y n)*P n at heq
  have h' : P (n+2)-P n-κ*(P n-P (n+1)) =
      (η^2*chordSlope η Y n-2*κ)*P n+
        (curvature η (Y n)-Q)*P n+(curvature η (Y (n+1))-Q)*P (n+1) := by
    unfold κ
    linear_combination heq
  change ((1-θ*κ)*(P (n+2)-P n-κ*(P n-P (n+1))) -
      θ*η^2*(P n*projectionBias F t (Y n)-P (n+1)*projectionBias F t (Y (n+1)))) /
    P n - _ = _
  rw [h']
  field_simp [(hp n).ne']
  <;> ring

#print axioms actual_projected_residual

#print axioms projectionBias_limit
#print axioms projected_pair_exact

end MAIS.CoinLine.Parity.SingleTail
