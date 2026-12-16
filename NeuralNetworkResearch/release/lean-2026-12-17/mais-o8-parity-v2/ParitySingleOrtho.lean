import ParitySinglePhysicalJac

/-! Gram--Schmidt for the actual two gradients, retaining the radial
identity line and the actual 600η coordinate bound. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Matrix Real Mixed
open scoped Topology
set_option maxRecDepth 4096

theorem dot_swap (X Y : Hidden) : dot X Y = dot Y X := by unfold dot;ring
theorem dot_add_left (X Y Z : Hidden) : dot (X+Y) Z = dot X Z+dot Y Z := by
  simp only [dot,Prod.fst_add,Prod.snd_add];ring
theorem dot_sub_left (X Y Z : Hidden) : dot (X-Y) Z = dot X Z-dot Y Z := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub];ring
theorem dot_smul_left (r : ℝ) (X Y : Hidden) : dot (r • X) Y = r*dot X Y := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
theorem dot_size (X : Hidden) : dot X X = size X := by unfold dot size;ring

theorem size_positive {X : Hidden} (hX : X ≠ 0) : 0 < size X := by
  by_contra! h
  unfold size at h
  apply hX
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change X.1 = 0
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [h,sq_nonneg X.2.1,sq_nonneg X.2.2]) (sq_nonneg _))
  · change X.2.1 = 0
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [h,sq_nonneg X.1,sq_nonneg X.2.2]) (sq_nonneg _))
  · change X.2.2 = 0
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [h,sq_nonneg X.1,sq_nonneg X.2.1]) (sq_nonneg _))

def eucl (X : Hidden) := Real.sqrt (size X)
def unitX (X : Hidden) := (eucl X)⁻¹ • X

theorem eucl_positive {X : Hidden} (h : X ≠ 0) : 0 < eucl X :=
  Real.sqrt_pos.mpr (size_positive h)

theorem unit_restore {X : Hidden} (h : X ≠ 0) : eucl X • unitX X = X := by
  rw [unitX,smul_smul,mul_inv_cancel₀ (eucl_positive h).ne',one_smul]

theorem unit_on {X : Hidden} (h : X ≠ 0) : dot (unitX X) (unitX X) = 1 := by
  unfold unitX
  rw [dot_smul_left,dot_swap X,dot_smul_left,dot_size]
  have ha : eucl X ^ 2 = size X := Real.sq_sqrt (size_positive h).le
  rw [←ha]
  field_simp [(eucl_positive h).ne']

theorem buildOrtho {X Y Z : Hidden} (hX : X≠0) (hZ : Z≠0)
    (hXZ : dot X Z=0) (hYZ : dot Y Z=0) (hXY : ∀ b : ℝ, Y ≠ b • X) :
    ∃ (e : Fin 3 → Hidden) (α β γ : ℝ),
      IsDotON e ∧ 0 < α ∧ 0 < γ ∧ X=α • e 0 ∧ Y=β • e 0+γ • e 1 := by
  let A := unitX X
  let b := dot Y A
  let T := Y-b • A
  let B := unitX T
  let C := unitX Z
  have hT : T≠0 := by
    intro he
    have e : Y = b • A := sub_eq_zero.mp he
    exact hXY (b*(eucl X)⁻¹) (by rw [e]; unfold A unitX; rw [smul_smul])
  have hAA : dot A A=1 := unit_on hX
  have hBB : dot B B=1 := unit_on hT
  have hCC : dot C C=1 := unit_on hZ
  have hTA : dot T A=0 := by unfold T b; rw [dot_sub_left,dot_smul_left,hAA,mul_one,sub_self]
  have hBA : dot B A=0 := by unfold B unitX; rw [dot_smul_left,hTA,mul_zero]
  have hAZ : dot A Z=0 := by unfold A unitX;rw [dot_smul_left,hXZ,mul_zero]
  have hTZ : dot T Z=0 := by unfold T; rw [dot_sub_left,dot_smul_left,hYZ,hAZ,mul_zero,sub_zero]
  have hCA : dot C A=0 := by unfold C unitX;rw [dot_smul_left,dot_swap Z A,hAZ,mul_zero]
  have hBZ : dot B Z=0 := by unfold B unitX;rw [dot_smul_left,hTZ,mul_zero]
  have hCB : dot C B=0 := by unfold C unitX;rw [dot_smul_left,dot_swap Z B,hBZ,mul_zero]
  refine ⟨![A,B,C],eucl X,b,eucl T,?_,eucl_positive hX,eucl_positive hT,(unit_restore hX).symm,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [dot_swap A B,dot_swap A C,dot_swap B C]
  · change Y=b • A+eucl T • B
    rw [show eucl T • B = T from unit_restore hT]
    unfold T
    rw [add_comm,sub_add_cancel]

theorem gradient_radial {M : Finset Site} {U : Hidden}
    (hm : Frozen.Admits M U) (hb : balanced U) : dot (gradient0 M) U = 0 := by
  have h : Frozen.dir M U=0 := by
    unfold Frozen.dir
    refine Eq.trans ?_ hb
    refine sum_congr rfl fun i _ => ?_
    rw [←hm i]
    split <;> simp
  rw [dir_eq_dot] at h
  linarith only [h]

theorem unit_gate_bound {U : Hidden} (h : dot U U = 1) (i : Site) :
    |g U i| ≤ 1200 := by
  let v := (p i:ℝ)
  let w := (c i:ℝ)
  have hv : v ≤ 827 := by
    change (p i:ℝ) ≤ 827
    have h : p i ≤ 827 := (encoded i).1
    exact_mod_cast h
  have hw : w ≤ 827 := by
    change (c i:ℝ) ≤ 827
    have h : c i ≤ 827 := (encoded i).2.2.1
    exact_mod_cast h
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have h0 : (g U i)^2 ≤ (dot U U)*(1+v^2+w^2) := by
    simp only [g,gate,x,dot]
    change (U.1+U.2.1*v+U.2.2*w)^2 ≤
      (U.1*U.1+U.2.1*U.2.1+U.2.2*U.2.2)*(1+v^2+w^2)
    nlinarith only [sq_nonneg (U.1*v-U.2.1),sq_nonneg (U.1*w-U.2.2),sq_nonneg (U.2.1*w-U.2.2*v)]
  rw [h,one_mul] at h0
  have h1 := pow_le_pow_left₀ hv0 hv 2
  have h2 := pow_le_pow_left₀ hw0 hw 2
  have hh := sq_abs (g U i)
  by_contra! hbad
  have hh0 := pow_lt_pow_left₀ hbad (by norm_num : (0:ℝ) ≤ 1200) (by norm_num : (2:ℕ) ≠ 0)
  nlinarith only [h0,h1,h2,hh,hh0]

theorem unit_gradient_bound {U : Hidden} (h : dot U U = 1) (M : Finset Site) :
    |dot (gradient0 M) U| ≤ 600 := by
  have hh : |Frozen.dir M U| ≤ 1200 := by
    unfold Frozen.dir
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (b:=∑ i : Site, weight eps i*1200)
    · refine sum_le_sum fun i _ => ?_
      have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
      split
      · rw [abs_mul,abs_mul,abs_label,abs_of_pos hw,mul_one]
        exact mul_le_mul_of_nonneg_left (unit_gate_bound h i) hw.le
      · rw [abs_zero];positivity
    · rw [←sum_mul,total_weight (by decide : 0 < L),one_mul]
  rw [dir_eq_dot,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith only [hh]

theorem physical_trap_of_independent {η : ℝ} {M N : Finset Site} {S : State}
    (he : 0<η) (hs : a S=0) (hM : Frozen.Admits M (u S)) (hN : Frozen.Admits N (u S))
    (hb : balanced (u S))
    (hU : u S ≠ 0) (h0 : gradient0 M ≠ 0)
    (h1 : ∀ b : ℝ, gradient0 N ≠ b • gradient0 M)
    (hq : 0<limitQ η (u S)-1) (hq' : limitQ η (u S)-1<1)
    (hfar : 16000000*η^2 < (2-limitQ η (u S))^2) :
    MAIS.Cone.LocalTrap parityVol (twoFlat η (M,N)) (coords 1 S) := by
  obtain ⟨e,α,β,γ,hON,hα,hγ,hg0,hg1⟩ := buildOrtho h0 hU
    (gradient_radial hM hb) (gradient_radial hN hb) h1
  have heq0 : dot (gradient0 M) (e 0) = α := by rw [hg0,dot_smul_left,hON 0 0];simp
  have heq1 : dot (gradient0 N) (e 0) = β := by
    rw [hg1,dot_add_left,dot_smul_left,dot_smul_left,hON 0 0,hON 1 0];norm_num
  have heq2 : dot (gradient0 N) (e 1) = γ := by
    rw [hg1,dot_add_left,dot_smul_left,dot_smul_left,hON 0 1,hON 1 1];norm_num
  have hup (i : Fin 3) (P : Finset Site) : |dot (gradient0 P) (e i)| ≤ 600 :=
    unit_gradient_bound (by rw [hON i i];simp) P
  have hlim : 4000*η < 2-limitQ η (u S) := by
    by_contra! hc
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2-limitQ η (u S) by linarith only [hq']) hc 2
    nlinarith only [hsq,hfar]
  have hsmall (t : ℝ) (h : |t|≤600) : |η*t| ≤ (1-(limitQ η (u S)-1)^2)/6 := by
    rw [abs_mul,abs_of_pos he]
    have h1 := mul_le_mul_of_nonneg_left h he.le
    have h2 := mul_nonneg (show 0 ≤ limitQ η (u S)-1 by linarith only [hq])
      (show 0 ≤ 2-limitQ η (u S) by linarith only [hq'])
    nlinarith only [h1,h2,hlim,he]
  apply physical_twoFlat_trap_of_ortho hs hM hN hb hON hg0 hg1 hq hq'
    (mul_pos he hα).ne' (mul_pos he hγ).ne'
  · apply hsmall; simpa only [heq0] using hup 0 M
  · apply hsmall; simpa only [heq1] using hup 0 N
  · apply hsmall; simpa only [heq2] using hup 1 N

#print axioms buildOrtho
#print axioms unit_gradient_bound
#print axioms physical_trap_of_independent
end MAIS.CoinLine.Parity.SingleTail
