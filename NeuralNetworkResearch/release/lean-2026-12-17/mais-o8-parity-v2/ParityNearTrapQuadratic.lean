import ParityQuadraticPower
import ParityBlockPowerTrap
import ParityCubicSplit
import Mathlib.Analysis.SpecificLimits.Normed

/-! The finite power method implements the original stable-basin test across
the entire physical near spectrum. Only the designated 2-periodic trajectories
will use this smooth-composition trap. -/
noncomputable section
namespace MAIS.Cone
open MeasureTheory Filter Set
open scoped Topology
set_option maxRecDepth 4096

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private theorem quad_complex_normal {T : W →L[ℝ] W} {s d : ℝ}
    (hQ : ∀ x, T (T x)=s • T x-d • x) (hd : 0 < d - (s/2)^2) :
    ∃ (J : W →L[ℝ] W) (z : ℂ), (∀ x, J (J x)=-x) ∧ T=realComplexAct J z := by
  let a := s/2
  let b := Real.sqrt (d-a^2)
  have hb : 0 < b := Real.sqrt_pos.mpr hd
  have hb2 : b^2=d-a^2 := Real.sq_sqrt hd.le
  let M := T-a • 1
  let J := b⁻¹ • M
  refine ⟨J,⟨a,b⟩,fun x => ?_,?_⟩
  · have H : M (M x) = -(b^2) • x := by
      change T (T x-a • x)-a • (T x-a • x) = -(b^2) • x
      rw [map_sub,map_smul,hQ,smul_sub,smul_smul,hb2]
      have ha : s=2*a := by unfold a; ring
      rw [ha,mul_smul,sq]
      module
    change b⁻¹ • M (b⁻¹ • M x)=-x
    rw [map_smul,smul_smul,H,smul_smul]
    rw [show b⁻¹*b⁻¹*-(b^2)=(-1:ℝ) by field_simp [hb.ne'],neg_one_smul]
  · ext x
    rw [realComplexAct_apply]
    change T x=a • x+b • (b⁻¹ • (T x-a • x))
    rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
    abel

private theorem quad_real_roots {s d : ℝ} (hd : d-(s/2)^2 ≤ 0) :
    ∃ a b : ℝ, a+b=s ∧ a*b=d ∧ a^2-s*a+d=0 ∧ b^2-s*b+d=0 := by
  let k := Real.sqrt ((s/2)^2-d)
  have hk : k^2=(s/2)^2-d := Real.sq_sqrt (sub_nonneg.mpr (by linarith only [hd]))
  refine ⟨s/2+k,s/2-k,by ring,?_,?_,?_⟩ <;> nlinarith only [hk]

private theorem exist_growth_gap {r K : ℝ} (hr : 1<r) (hK : 0≤K) :
    ∃ n : ℕ, 1+(n:ℝ)*K < r^n := by
  have hdiv : Tendsto (fun n : ℕ => (1+(n:ℝ)*K)/r^n) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    have h2 := h0.add (h1.mul_const K)
    simpa only [pow_zero,pow_one,zero_mul,add_zero,div_add_div_same,div_mul_eq_mul_div] using h2
  obtain ⟨n,hn⟩ := (hdiv.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨n,by simpa using (div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) n)).mp hn⟩

private theorem block_iter {L R : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {A : E →L[ℝ] E} (C : E ≃L[ℝ] (ℝ × (L × R))) (T : L →L[ℝ] L) (r : ℝ)
    (h : ∀ x : ℝ × (L × R), C (A (C.symm x))=(x.1,(T x.2.1,r • x.2.2))) :
    ∀ (n : ℕ) (x : ℝ × (L × R)), C ((A^n) (C.symm x))=(x.1,((T^n) x.2.1,r^n • x.2.2)) := by
  intro n x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,←C.symm_apply_apply ((A^n) (C.symm x)),ih,
      h,pow_succ',ContinuousLinearMap.mul_apply,pow_succ',smul_smul]

def rotateCut {L R : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup R] [NormedSpace ℝ R] :
    (ℝ × (L × R)) ≃L[ℝ] ((ℝ × L) × R) :=
  { toLinearEquiv :=
      { toFun := fun x => ((x.1,x.2.1),x.2.2)
        invFun := fun x => (x.1.1,(x.1.2,x.2))
        left_inv := by rintro ⟨⟩; rfl
        right_inv := by rintro ⟨⟩; rfl
        map_add' := by intro;intro;rfl
        map_smul' := by intro;intro;rfl }
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem trap_split_smooth (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {A : E →L[ℝ] E} {w : E} (hf : HasStrictFDerivAt f A w) (hfix : f w=w)
    {r s d : ℝ} (hr : 1<r) {B : W →L[ℝ] W} (S : CubicSplit B r s d)
    (P : E ≃L[ℝ] (ℝ × W)) (hP : ∀ x : ℝ × W, P (A (P.symm x))=(x.1,B x.2))
    (hRoots : ∀ t, t^2-s*t+d=0 → t∈Ioc 0 1) : LocalTrap μ f w := by
  let C : E ≃L[ℝ] (ℝ × (S.left × S.right)) :=
    P.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr S.equiv.symm)
  have hC (x : ℝ × (S.left × S.right)) :
      C (A (C.symm x))=(x.1,(S.block x.2.1,r • x.2.2)) := by
    have H := hP (x.1,S.equiv x.2)
    change (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr S.equiv.symm)
      (P (A (P.symm (x.1,S.equiv x.2))))) = _
    rw [H,S.spec x.2]
    simp
  have hI := block_iter C S.block r hC
  obtain ⟨v,hv⟩ := S.hasRight
  have small (K : ℝ) (hK : 0≤K)
      (hL : ∀ n : ℕ, ∀ x : S.left, ‖((S.block^n) x)‖ ≤ (1+(n:ℝ)*K)*‖x‖) : LocalTrap μ f w := by
    obtain ⟨n,hn⟩ := exist_growth_gap hr hK
    let D := C.trans (rotateCut (L:=S.left) (R:=S.right))
    have h1 : 0≤1+(n:ℝ)*K := by positivity
    have h2 : 1≤1+(n:ℝ)*K := by nlinarith only [mul_nonneg (Nat.cast_nonneg n) hK]
    refine localTrap_of_block_power μ hf hfix D (n:=n) (l:=1+(n:ℝ)*K) (r:=r^n)
      (by simpa only [max_eq_right h2] using hn) h1 (fun x => ?_) (fun x => ?_) v hv
    · have H := congrArg (rotateCut (L:=S.left) (R:=S.right)) (hI n (x.1.1,(x.1.2,x.2)))
      change D ((A^n) (D.symm x)) = ((x.1.1,(S.block^n) x.1.2),r^n • x.2) at H
      rw [H]
      simp only [Prod.norm_def,mul_max_of_nonneg _ _ h1]
      exact max_le_max (le_mul_of_one_le_left (norm_nonneg _) h2) (hL n x.1.2)
    · have H := congrArg (rotateCut (L:=S.left) (R:=S.right)) (hI n (x.1.1,(x.1.2,x.2)))
      change D ((A^n) (D.symm x)) = ((x.1.1,(S.block^n) x.1.2),r^n • x.2) at H
      rw [H,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (zero_lt_one.trans hr) _)]
  by_cases hd : 0 < d-(s/2)^2
  · obtain ⟨J,z,hJ,heq⟩ := quad_complex_normal S.quad hd
    by_cases hz : ‖z‖ ≤ 1
    · let K := ‖J‖
      have hK : 0≤K := norm_nonneg _
      -- The case n=0 is the identity. Any n>0 pays for the fixed bound 1+‖J‖.
      refine small K hK (fun n x => ?_)
      cases n with
      | zero => simp
      | succ n =>
        rw [heq]
        apply (complex_quadratic_power_bound J hJ z _ _).trans
        have hpow := pow_le_one₀ (norm_nonneg z) hz (n:=n+1)
        have hmul := mul_le_of_le_one_left (show 0≤1+‖J‖ by positivity) hpow
        have hKK : (1+‖J‖) ≤ 1+(↑(n+1):ℝ)*K := by
          dsimp [K]
          push_cast
          nlinarith only [mul_nonneg (Nat.cast_nonneg n) hK]
        exact mul_le_mul_of_nonneg_right (hmul.trans hKK) (norm_nonneg _)
    · have hz' : 1<‖z‖ := lt_of_not_ge hz
      have hz0 : z ≠ 0 := by
        intro h
        simp [h] at hz'
        exact (by norm_num : ¬ (1:ℝ)<0) hz'
      obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1+‖J‖) hz'
      have hn0 : 0<n := by
        by_contra! H
        have h : n=0 := Nat.eq_zero_of_le_zero H
        rw [h,pow_zero] at hn
        linarith only [hn,norm_nonneg J]
      have hnn : 1<r^n := one_lt_pow₀ hr hn0.ne'
      have hdiv : 1<‖z‖^n/(1+‖J‖) := (lt_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hn)
      let xlo := min (r^n) (‖z‖^n/(1+‖J‖))
      have hxlo : 1<xlo := lt_min hnn hdiv
      have hv0 : ((0,v) : S.left × S.right) ≠ 0 := fun h => hv (congrArg Prod.snd h)
      refine localTrap_of_block_power μ hf hfix C (n:=n) (l:=1) (r:=xlo)
        (by simpa only [max_self] using hxlo) zero_le_one (fun x => ?_) (fun x => ?_) (0,v) hv0
      · rw [hI,one_mul]
      · rw [hI,Prod.norm_def,Prod.norm_def,mul_max_of_nonneg _ _ (zero_lt_one.trans hxlo).le]
        refine max_le_max ?_ ?_
        · rw [heq]
          exact (mul_le_mul_of_nonneg_right (min_le_right ..) (norm_nonneg _)).trans
            (complex_quadratic_power_lower J hJ hz0 n x.2.1)
        · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (zero_lt_one.trans hr) _)]
          exact mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg _)
  · obtain ⟨a,b,hs,hab,ha,hb⟩ := quad_real_roots (le_of_not_gt hd)
    have H (x : S.left) : S.block (S.block x)=(a+b) • S.block x-(a*b) • x := by
      rw [hs,hab,S.quad]
    obtain ⟨K,hK,hKpow⟩ := real_quadratic_power_bound S.block
      (by rw [abs_of_pos (hRoots a ha).1]; exact (hRoots a ha).2)
      (by rw [abs_of_pos (hRoots b hb).1]; exact (hRoots b hb).2) H
    exact small K hK hKpow

#print axioms trap_split_smooth
end MAIS.Cone
