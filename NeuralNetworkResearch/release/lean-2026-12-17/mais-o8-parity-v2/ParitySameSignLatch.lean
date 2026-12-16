import ParitySameSignLatchScalar

/-! Phase orientation and exact physical ratio coefficients. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Filter Finset Real
open scoped Topology
attribute [local irreducible] live
set_option maxHeartbeats 500000

def orientGate (ζ : ℝ) (t : Site) (S : State) := ζ*g (u S) t
def orientedMask (U : Hidden) (t : Site) (ζ : ℝ) (on : Bool) : Finset Site :=
  if ζ=1 then (if on then insert t (live L U) else live L U)
  else (if on then live L U else insert t (live L U))
def orientedGrad (t : Site) (M : Finset Site) : Hidden := label t • gradient0 M
def orientedSlope (ζ : ℝ) (t : Site) (M : Finset Site) := ζ*label t*normal M t
def orientedActual (ζ : ℝ) (t : Site) (M : Finset Site) (S : State) :=
  ζ*label t*actual M t S

theorem orientedActual_limit {Y : ℕ → State} {U : Hidden}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (ζ : ℝ) (t : Site) (M : Finset Site) :
    Tendsto (fun n => orientedActual ζ t M (Y n)) atTop (𝓝 (orientedSlope ζ t M)) :=
  (actual_limit ha hu M t).const_mul _

theorem oriented_actual_step (η ζ : ℝ) (t : Site) (S : State) :
    orientGate ζ t (update L eps η S) - orientGate ζ t S =
      η*signedRead t S*orientedActual ζ t (live L (u S)) S := by
  have hl : label t ^ 2 = 1 := by rw [←sq_abs,abs_label,one_pow]
  unfold orientGate signedRead orientedActual g
  rw [full_gate]
  change _ = η*(label t*a S)*(ζ*label t*actual (live L (u S)) t S)
  unfold actual
  linear_combination -η*a S*ζ*(∑ i ∈ live L (u S), Mixed.residual eps S i * label i * ip (x i) (x t))*hl

theorem orient_mask_tail {Y : ℕ → State} {U : Hidden} {t : Site} {ζ : ℝ}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (ht : g U t=0) (huniq : ∀ i, i ≠ t → g U i ≠ 0)
    (hclean : ∀ n, g (u (Y n)) t ≠ 0) (hζ : ζ=1 ∨ ζ = -1) :
    ∀ᶠ n in atTop, live L (u (Y n)) =
      orientedMask U t ζ (decide (0 < orientGate ζ t (Y n))) := by
  filter_upwards [eventual_mask_eq hu ht huniq] with n h
  rcases hζ with rfl|rfl
  · simpa [orientedMask,orientGate] using h
  · rcases lt_or_gt_of_ne (hclean n) with hn|hn
    · simpa [orientedMask,orientGate,hn,hn.not_gt,show (-1:ℝ) ≠ 1 by norm_num] using h
    · simpa [orientedMask,orientGate,hn,hn.not_gt,show (-1:ℝ) ≠ 1 by norm_num] using h

def ratioK (η : ℝ) (Y : ℕ → State) (n : ℕ) := 2-curvature η (Y n)
def ratioB (η : ℝ) (Y : ℕ → State) (n : ℕ) :=
  rate Y n*(ratioK η Y (n+1)+rate Y (n+1))
def spanP (Y : ℕ → State) (n : ℕ) := rate Y n * rate Y (n+1)

theorem spanP_pos {Y : ℕ → State} (ha0 : ∀ n, a (Y n) ≠ 0) (n : ℕ) : 0 < spanP Y n :=
  mul_pos (div_pos (abs_pos.mpr (ha0 _)) (abs_pos.mpr (ha0 _)))
    (div_pos (abs_pos.mpr (ha0 _)) (abs_pos.mpr (ha0 _)))

theorem span_pair₀ (η : ℝ) (Y : ℕ → State) (n : ℕ) :
    spanP Y n = ratioB η Y n - ratioK η Y (n+1) * rate Y n := by
  unfold spanP ratioB; ring

theorem span_pair₁ (η : ℝ) (Y : ℕ → State) (n : ℕ) :
    rate Y (n+2)*spanP Y n =
      ratioB η Y (n+1)*rate Y n - ratioK η Y (n+2)*spanP Y n := by
  unfold spanP ratioB
  rw [show n+1+1=n+2 by omega]; ring

theorem ratioB_smooth {η : ℝ} {Y : ℕ → State}
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    {M : Finset Site} {n : ℕ}
    (hAlt₀ : 0<a (Y (n+1)) ↔ ¬0<a (Y n))
    (hAlt₁ : 0<a (Y (n+2)) ↔ ¬0<a (Y (n+1)))
    (hM : live L (u (Y n)) = M) (hM' : live L (u (Y (n+1))) = M) :
    ratioB η Y n = curvature η (Y n)-1 +
      η^2*dot (gradient0 M) (gradient (Y n) M) := by
  have hg : grad0 (Y (n+1))-grad0 (Y n) =
      η*a (Y n)*dot (gradient0 M) (gradient (Y n) M) := by
    rw [grad0_dot_live (Y (n+1)),grad0_dot_live (Y n),hM,hM',hy n,hidden_step_gradient,hM,
      dot_add_right,dot_smul_right]
    ring
  have hp (k : ℕ) : 0 < amplitude Y k := abs_pos.mpr (ha0 k)
  have hAlt := alternate_exact hy ha0 hAlt₀ hAlt₁ hg
  unfold ratioB ratioK rate
  field_simp [(hp n).ne',(hp (n+1)).ne']
  linarith only [hAlt]

theorem ratioB_smooth_tame {η : ℝ} {Y : ℕ → State} {U : Hidden}
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0) (hAlt : Alternates Y)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (M : Finset Site) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop,
      live L (u (Y n)) = M → live L (u (Y (n+1))) = M →
      |ratioB η Y n - (limitQ η U-1+η^2*size (gradient0 M))| < e := by
  have hCont : Continuous (dot (gradient0 M)) := by unfold dot; fun_prop
  have hD := (hCont.tendsto _).comp (gradient_limit ha hu M)
  have hh := (((curvature_limit η ha hu).sub_const 1).add (hD.const_mul (η^2))).sub_const
    (limitQ η U-1+η^2*size (gradient0 M))
  rw [dot_size,sub_self] at hh
  have hE := hh.abs.eventually (show Set.Iio e ∈ 𝓝 |(0:ℝ)| by simpa using gt_mem_nhds he)
  have sh := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop)
  filter_upwards [hAlt, sh.eventually hAlt, hE] with n hA hA' hn hM hM'
  rw [ratioB_smooth hy ha0 hA hA' hM hM']
  exact hn

#print axioms orient_mask_tail
#print axioms ratioB_smooth_tame
end MAIS.CoinLine.Parity.SingleTail

