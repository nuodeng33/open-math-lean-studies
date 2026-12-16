import ParityCrossAligned
/-! Signed routing for the same-sign branch. A is the mask on all
sufficiently late positive starts. B may occur at negative starts.
We never infer that A and B are the positive/negative masks by name. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

variable {A B : Finset Site}

structure Aligned (η : ℝ) (Y : ℕ → State) (U : Hidden) (t : Site) (A B : Finset Site) (j : ℕ) : Prop where
  he : 0 < η
  he' : η ≤ ηA
  hy : motion η Y
  ha0 : ∀ n, a (Y n) ≠ 0
  ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0)
  hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)
  hAlt : Alternates Y
  hql : η/2 < limitQ η U-1
  hqu : limitQ η U < 2
  hb : balanced U
  ht : g U t=0
  huniq : ∀ i, i≠t → g U i≠0
  side : (A=live L U ∧ B=insert t (live L U) ∧ 0<label t*normal A t) ∨
      (A=insert t (live L U) ∧ B=live L U ∧ label t*normal A t<0)
  pos : ∀ᶠ n in atTop, 0 < signedRead t (Y (J j n))
  low : ∀ᶠ n in atTop, M Y j n=A

def mid (Y : ℕ → State) (j n : ℕ) := live L (u (Y (J j n+1)))

def amplitudeC (η σ : ℝ) (A : Finset Site) (X : State) :=
   |a X| - η*σ/2*dot (gradient0 A) (u X)

def smoothC (η : ℝ) (Y : ℕ → State) (t : Site) (A : Finset Site) (j n : ℕ) :=
   amplitudeC η (label t) A (Y (J j n))

theorem Aligned.off (h : Aligned η Y U t A B j) : t ∉ live L U := by
  rw [mem_live,h.ht];exact lt_irrefl _

theorem Aligned.ne (h : Aligned η Y U t A B j) : A ≠ B := by
  intro he
  apply h.off
  rcases h.side with ⟨ha,hb,_⟩|⟨ha,hb,_⟩
  · rw [←ha,he,hb];exact Finset.mem_insert_self _ _
  · rw [←hb,←he,ha];exact Finset.mem_insert_self _ _

theorem Aligned.which (h : Aligned η Y U t A B j) :
    ∀ᶠ n in atTop, mid Y j n = A ∨ mid Y j n = B := by
  have hs : Tendsto (fun n => J j n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) (J_tendsto j)
  filter_upwards [hs.eventually (unique_tie_two_masks h.hu h.ht h.huniq)] with n hn
  rcases h.side with ⟨ha,hb,_⟩|⟨ha,hb,_⟩
  · rw [ha,hb];exact hn
  · rw [ha,hb];exact hn.symm

theorem Aligned.Ppos (h : Aligned η Y U t A B j) (n : ℕ) : 0<P Y j n :=
  abs_pos.mpr (h.ha0 _)

theorem Aligned.admissible (h : Aligned η Y U t A B j) :
    Frozen.Admits A U ∧ Frozen.Admits B U := by
  rcases h.side with ⟨ha,hb,_⟩|⟨ha,hb,_⟩
  · rw [ha,hb];exact ⟨admits_live U,admits_insert_tie h.ht⟩
  · rw [ha,hb];exact ⟨admits_insert_tie h.ht,admits_live U⟩

theorem Aligned.cross (h : Aligned η Y U t A B j) :
    size (gradient0 A) < dot (gradient0 A) (gradient0 B) := by
  have hw := half_pos (weight_pos input.2.2.1 input.2.2.2.1.le t)
  rcases h.side with ⟨ha,hb,hs⟩|⟨ha,hb,hs⟩
  · have hg : gradient0 B=gradient0 A+coeff0 t • headVec t := by
      rw [ha,hb,insert_grad h.off]
    rw [hg,dot_add_right,dot_size,dot_smul_right,dot_grad,coeff0]
    linarith only [mul_pos hw hs]
  · have hg : gradient0 B=gradient0 A-coeff0 t • headVec t := by
      rw [ha,hb,insert_grad h.off,add_sub_cancel_right]
    rw [hg,dot_sub_right,dot_size,dot_smul_right,dot_grad,coeff0]
    linarith only [mul_neg_of_pos_of_neg hw hs]

theorem Aligned.strictK (h : Aligned η Y U t A B j) :
    size (gradient0 A) < size (gradient0 B) := by
  have hx := h.cross
  generalize gradient0 A = x, gradient0 B = y at hx ⊢
  unfold dot at hx
  unfold size at hx ⊢
  nlinarith only [hx,sq_nonneg (x.1-y.1),sq_nonneg (x.2.1-y.2.1),sq_nonneg (x.2.2-y.2.2)]

theorem Aligned.mid_below (h : Aligned η Y U t A B j) :
    ∀ᶠ n in atTop, label t * dot (gradient0 A) (u (Y (J j n+1))) ≤
      label t * grad0 (Y (J j n+1)) := by
  have hw := half_pos (weight_pos input.2.2.1 input.2.2.2.1.le t)
  have hs : Tendsto (fun n => J j n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) (J_tendsto j)
  have hcoeff : label t * coeff0 t = weight eps t/2 := by
    unfold coeff0
    linear_combination weight eps t/2 * label_sq t
  filter_upwards [hs.eventually (eventual_mask_eq h.hu h.ht h.huniq)] with n hn
  rw [grad0_single_hinge _ h.off hn,mul_add,←mul_assoc _ (coeff0 _),hcoeff]
  rcases h.side with ⟨ha,_,_⟩|⟨ha,_,_⟩
  · rw [ha]
    exact le_add_of_nonneg_right (mul_nonneg hw.le (le_max_right _ _))
  · rw [ha,insert_grad h.off,dot_add_left,dot_smul_left,dot_head_gate,
        mul_add,←mul_assoc _ (coeff0 _),hcoeff]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hw.le) _

theorem aligned_increment (η σ : ℝ) (hs : σ^2=1) (A : Finset Site)
    {X X' : State} (hu : X'=update L eps η X)
    (hx : a X=σ*|a X|) (hx' : a X'= -σ*|a X'|) :
    amplitudeC η (-σ) A X'-amplitudeC η σ A X =
      (curvature η X-2+η^2/2 * dot (gradient0 A) (gradient X (live L (u X)))) * |a X| +
        η*σ*(dot (gradient0 A) (u X) - grad0 X) := by
  have hc := scalar_pair_readouts hs hu hx hx'
  have hd : dot (gradient0 A) (u X') = dot (gradient0 A) (u X) +
      η*(σ*|a X|)*dot (gradient0 A) (gradient X (live L (u X))) := by
    rw [hu,hidden_step_gradient,dot_add_right,dot_smul_right]
    exact congrArg (fun z => dot (gradient0 A) (u X) + η*z * dot (gradient0 A) (gradient X (live L (u X)))) hx
  rw [amplitudeC,amplitudeC,hd]
  linear_combination -hc +
    (η^2/2 * |a X| * dot (gradient0 A) (gradient X (live L (u X))))*hs

#print axioms Aligned.cross
#print axioms aligned_increment
end MAIS.CoinLine.Parity.Sparse
end

/-! First-order amplitude law and both-sided bounds at positive starts.
The estimate is joint over arbitrary lengths of actual mixed-mask runs. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

variable {A B : Finset Site}


def N (Y : ℕ → State) (j n : ℕ) := amplitude Y (J j n+1)

def incRate (η : ℝ) (A I : Finset Site) (X : State) :=
   curvature η X - 2 + η^2/2 * dot (gradient0 A) (gradient X I)
def incLimit (η : ℝ) (U : Hidden) (A I : Finset Site) :=
   limitQ η U - 2 + η^2/2 * dot (gradient0 A) (gradient0 I)

theorem Aligned.limitRate (h : Aligned η Y U t A B j) (I : Finset Site) :
    Tendsto (fun n => incRate η A I (Y n)) atTop (𝓝 (incLimit η U A I)) := by
  have hc : Continuous (dot (gradient0 A)) := by unfold dot;fun_prop
  exact ((curvature_limit η h.ha h.hu).sub_const 2).add
    (((hc.tendsto _).comp (gradient_limit h.ha h.hu I)).const_mul (η^2/2))

theorem inc_self : incLimit η U A A = SingleTail.exponent η U A / 2 := by
  rw [incLimit,dot_size,SingleTail.exponent]
  ring

theorem Aligned.C_lim (h : Aligned η Y U t A B j) :
    Tendsto (smoothC η Y t A j) atTop (𝓝 0) := by
  have hc : Continuous (dot (gradient0 A)) := by unfold dot;fun_prop
  have hh := ((h.ha.abs.sub (((hc.tendsto _).comp h.hu).const_mul (η*label t/2))).comp (J_tendsto j))
  rw [abs_zero,gradient_radial h.admissible.1 h.hb,mul_zero,sub_zero] at hh
  exact hh

theorem Aligned.neg (h : Aligned η Y U t A B j) :
    ∀ᶠ n in atTop, signedRead t (Y (J j n + 1)) < 0 := by
  filter_upwards [h.pos,(J_tendsto j).eventually (oriented_alternates h.ha0 h.hAlt t)]
    with n hn hv
  exact lt_of_le_of_ne (le_of_not_gt fun he => (hv.mp he) hn) (signedRead_ne t (h.ha0 _))

theorem Aligned.C_pair (h : Aligned η Y U t A B j) :
    ∀ᶠ n in atTop, smoothC η Y t A j (n+1)-smoothC η Y t A j n =
      incRate η A A (Y (J j n))*P Y j n +
        incRate η A (mid Y j n) (Y (J j n+1))*N Y j n +
        η*(label t * grad0 (Y (J j n+1)) - label t * dot (gradient0 A) (u (Y (J j n+1)))) := by
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  filter_upwards [h.low,h.pos,h.neg,hs.eventually h.pos] with n ha hp hn hp'
  have h0 := aligned_increment η (label t) (label_sq t) A (h.hy (J j n))
    (oriented_as_amplitude hp) (oriented_as_neg_amplitude hn)
  have h1 := aligned_increment η (-label t) (by rw [neg_sq,label_sq]) A (h.hy (J j n+1))
    (oriented_as_neg_amplitude hn) (by rw [neg_neg,←J_next];exact oriented_as_amplitude hp')
  rw [grad0_dot_live,show live L (u (Y (J j n)))=A from ha] at h0
  rw [neg_neg] at h1
  simp only [smoothC,incRate,mid,P,N,amplitude,J_next]
  linear_combination h0 + h1

theorem Aligned.ratio (h : Aligned η Y U t A B j) :
    ∃ r R : ℝ, 0<r ∧ 0<R ∧ ∀ᶠ n in atTop,
      r * P Y j n ≤ N Y j n ∧ N Y j n ≤ R * P Y j n ∧ P Y j (n+1) ≤ R * N Y j n := by
  obtain ⟨l,R,hl,hR,hr⟩ := physical_ratio_bound h.he h.he' h.hy h.ha0 h.ha h.hu h.hAlt h.hql h.hqu
  have hu : Tendsto (fun n => J j n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) (J_tendsto j)
  refine ⟨l,R,hl,hR,?_⟩
  filter_upwards [(J_tendsto j).eventually hr,hu.eventually hr] with n hn hh
  have hp : 0 < amplitude Y (J j n+1) := abs_pos.mpr (h.ha0 _)
  simp only [P,N,J_next]
  exact ⟨(le_div_iff₀ (h.Ppos n)).mp hn.1,(div_le_iff₀ (h.Ppos n)).mp hn.2,(div_le_iff₀ hp).mp hh.2⟩

theorem Aligned.C_bounds (h : Aligned η Y U t A B j) :
    ∃ R : ℝ, 0<R ∧ ∀ᶠ n in atTop, P Y j n / 2 ≤ smoothC η Y t A j n ∧
      smoothC η Y t A j n ≤ R * P Y j n ∧ smoothC η Y t A j (n+1) ≤ R * P Y j n := by
  obtain ⟨_,R,_,hR,hr⟩ := h.ratio
  have hh := (curvature_limit η h.ha h.hu).comp (J_tendsto j)
  have hq : 0 < limitQ η U := by linarith [h.hql,h.he]
  have hu : ∀ᶠ n in atTop, P Y j n/2 ≤ smoothC η Y t A j n ∧
      smoothC η Y t A j n ≤ (2+R)*P Y j n := by
    filter_upwards [hr,h.low,h.pos,h.neg,hh.eventually (gt_mem_nhds h.hqu),
      hh.eventually (lt_mem_nhds hq)] with n hn ha hp hm h1 h2
    have he := scalar_pair_readouts (label_sq t) (h.hy (J j n))
      (oriented_as_amplitude hp) (oriented_as_neg_amplitude hm)
    rw [grad0_dot_live,show live L (u (Y (J j n)))=A from ha] at he
    have hc : smoothC η Y t A j n =
        ((3-curvature η (Y (J j n))) * P Y j n + N Y j n)/2 := by
      unfold smoothC amplitudeC P N amplitude
      linear_combination 1/2*he
    rw [hc]
    have h3 := mul_lt_mul_of_pos_right h1 (h.Ppos n)
    have h4 := mul_pos h2 (h.Ppos n)
    have h5 : 0 < N Y j n := abs_pos.mpr (h.ha0 _)
    simp only [Function.comp_apply] at h3 h4
    constructor <;> linarith only [h3,h4,h5,h.Ppos n,hn.2.1]
  have h1 : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  refine ⟨(2+R)+(2+R)*(R*R),by positivity,?_⟩
  filter_upwards [hu,h1.eventually hu,hr] with n hn hn1 hr
  have h3 := hn1.2.trans (mul_le_mul_of_nonneg_left
    (hr.2.2.trans (mul_le_mul_of_nonneg_left hr.2.1 hR.le)) (by positivity))
  refine ⟨hn.1,hn.2.trans (mul_le_mul_of_nonneg_right (by simp; positivity) (h.Ppos n).le),?_⟩
  linarith only [h3,mul_pos (show 0<2+R by positivity) (h.Ppos n)]

theorem Aligned.decay (h : Aligned η Y U t A B j) (hl : SingleTail.exponent η U A < 0) :
    ∃ R c : ℝ, 0<R ∧ 0<c ∧ Tendsto (smoothC η Y t A j) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, P Y j n / 2 ≤ smoothC η Y t A j n ∧
        smoothC η Y t A j n ≤ R * P Y j n ∧ smoothC η Y t A j (n+1) ≤ R * P Y j n ∧
        (mid Y j n=A → smoothC η Y t A j (n+1)-smoothC η Y t A j n ≤ -c*P Y j n) := by
  obtain ⟨R,hR,hr⟩ := h.C_bounds
  let c := -SingleTail.exponent η U A / 4
  have hc : 0<c := by unfold c;linarith
  have hn : incLimit η U A A < -c := by rw [inc_self];unfold c;linarith
  have hf := (h.limitRate A).eventually (gt_mem_nhds hn)
  have hu : Tendsto (fun n => J j n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) (J_tendsto j)
  refine ⟨R,c,hR,hc,h.C_lim,?_⟩
  filter_upwards [hr,h.C_pair,(J_tendsto j).eventually hf,hu.eventually hf] with n hr he hp hm
  refine ⟨hr.1,hr.2.1,hr.2.2,fun hmid => ?_⟩
  rw [he,grad0_dot_live,show live L (u (Y (J j n+1)))=A from hmid,hmid,
    sub_self,mul_zero,add_zero]
  have h5 : 0 < N Y j n := abs_pos.mpr (h.ha0 _)
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (hm.trans (neg_lt_zero.mpr hc)).le h5.le)).trans
       (mul_le_mul_of_nonneg_right hp.le (h.Ppos n).le)

#print axioms Aligned.decay
end MAIS.CoinLine.Parity.Sparse
end

