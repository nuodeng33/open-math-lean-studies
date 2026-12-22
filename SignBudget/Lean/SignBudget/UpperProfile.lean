module

public import SignBudget.UpperShape
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# The leading upper estimate from the degree-seven ripple
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

open Set Filter Topology Polynomial
noncomputable section
namespace SignBudget.Four

def Tseven (x : ℝ) := 64*x^7-112*x^5+56*x^3-7*x

theorem Tseven_bound {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : |Tseven x| ≤ 1 := by
  have hsq : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hi : 1-(Tseven x)^2 = (1-x^2)*(64*x^6-80*x^4+24*x^2-1)^2 := by
    unfold Tseven
    ring
  have hm : 0 ≤ 1-(Tseven x)^2 := hi.symm ▸ mul_nonneg hsq (sq_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith

theorem bump7_eval {h : ℝ} (hp : 0 < h) (x : ℝ) :
    (bump7 h).eval x = h^7/64*x*Tseven ((x^2-1+h)/h) := by
  simp only [bump7,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,Tseven]
  field_simp
  ring

theorem bump7_estimate {x h : ℝ} (hp : 0 < h) (hx : |x| ∈ Icc (1-h) 1) :
    |(bump7 h).eval x| ≤ h^7/64 := by
  have hs : (x^2-1+h)/h ∈ Icc (-1:ℝ) 1 := by
    have hl : 0 ≤ 1-x^2 := by nlinarith [abs_nonneg x,hx.2,sq_abs x]
    have hu : 1-x^2 ≤ 2*h := by nlinarith [hx.1,sq_abs x,sq_nonneg (1-|x|)]
    constructor
    · rw [le_div_iff₀ hp];linarith
    · rw [div_le_iff₀ hp];linarith
  rw [bump7_eval hp,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < h^7/64)]
  exact (mul_le_of_le_one_right (by positivity) (Tseven_bound hs)).trans
    (mul_le_of_le_one_right (by positivity) hx.2)

def rest7 (a x : ℝ) := (429/2048)*(a*Z.eval x+(-(1/429))*hermite.eval x)

private theorem contact8 (a : ℝ) (w : Bool) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (-1:ℝ) 1,
      |rest7 a x-Jets.point w| ≤ K*|x-Jets.point w|^8 := by
  obtain ⟨p,he⟩ := endpoint w
  obtain ⟨q,hf⟩ := endpoint_Z w
  let f := fun x => (429*a*q.eval x-p.eval x)/2048
  have hc : Continuous f :=
    ((continuous_const.mul (Polynomial.continuous q)).sub (Polynomial.continuous p)).div_const _
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hp := congrArg (eval x) he
  have hq := congrArg (eval x) hf
  simp only [eval_sub,eval_C,eval_pow,eval_X,eval_mul] at hp hq
  have hid : rest7 a x-Jets.point w = f x*(x-Jets.point w)^8 := by
    unfold rest7 f
    rw [hq]
    linear_combination -hp / 2048
  have hm := hA x hx
  rw [Real.norm_eq_abs] at hm
  rw [hid,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (hm.trans (le_max_right _ _)) (by positivity)

private theorem rest7_estimate (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x ∈ Icc (1-h) 1,
      |rest7 a x-1| ≤ K*h^8 ∧ |rest7 a (-x)+1| ≤ K*h^8 := by
  obtain ⟨A,hA,ha⟩ := contact8 a true
  obtain ⟨B,_,hb⟩ := contact8 a false
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro h hp h1 x hx
  have hu : |x-1| ≤ h := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
  have hv : |-x+1| ≤ h := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
  have ha' := ha x ⟨by linarith [hx.1],hx.2⟩
  have hb' := hb (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
  simp only [Jets.point, Bool.false_eq_true, ite_false,ite_true,sub_neg_eq_add] at ha' hb'
  constructor
  · exact ha'.trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ (abs_nonneg _) hu 8) (by positivity) (by positivity))
  · exact hb'.trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (abs_nonneg _) hv 8) (by positivity) (by positivity))

private theorem profile_bound {a K h b B : ℝ} (hp : 0 < h) (h1 : h ≤ 1) (hk : 0 < K)
    (hb : b ∈ Ioo (0:ℝ) B)
    (hrest : ∀ x ∈ Icc (1-h) 1,
      |rest7 a x-1| ≤ K*h^8 ∧ |rest7 a (-x)+1| ≤ K*h^8) :
    Fits (C (429/2048) * shape7 a h b) (1-h) ((K*h+429*B/131072)*h^7) := by
  have hB := hb.1.trans hb.2
  refine ⟨by positivity,?_⟩
  intro x hx
  have step (y d : ℝ) (hy : |y| ∈ Icc (1-h) 1) (he : |rest7 a y-d| ≤ K*h^8) :
      |(C (429/2048) * shape7 a h b).eval y-d| ≤ (K*h+429*B/131072)*h^7 := by
    have hi : (C (429/2048)*shape7 a h b).eval y-d =
        (rest7 a y-d)+(429/2048)*b*(bump7 h).eval y := by
      simp only [shape7,rest7,eval_mul,eval_add,eval_C]
      ring
    rw [hi]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (mul_pos (by norm_num) hb.1)]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hb.2.le (by norm_num : (0:ℝ) ≤ 429/2048))
      (bump7_estimate hp hy) (abs_nonneg _) (by positivity)
    linarith only [he,hm]
  have hh : |x| ∈ Icc (1-h) 1 := by rw [abs_of_nonneg (by linarith [hx.1])];exact hx
  exact ⟨step x 1 hh (hrest x hx).1,by
    simpa only [sub_neg_eq_add] using step (-x) (-1) (by rwa [abs_neg])
      (by rw [sub_neg_eq_add];exact (hrest x hx).2)⟩

theorem upper_given_signs {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hnear : ∀ᶠ t in 𝓝 b, t ≠ b → 0 < (t-b)*obstructionAt (C a*Z + remainder7 t 0))
    (h₁ : bottomEquation (normalizeAt a (C a*Z + remainder7 b 0)) 1 < 0)
    (h₂ : 0 < bottomEquation (normalizeAt a (C a*Z + remainder7 b 0)) 4)
    {u : ℝ} (hu : 429*b/131072 < u) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, E 4 (1-h)/h^7 ≤ u := by
  obtain ⟨K,hK,hr⟩ := rest7_estimate a
  let B := (b+u*131072/429)/2
  have hu' : b < B := by unfold B;linarith
  have hf : K*0+429*B/131072 < u := by unfold B;linarith
  have hc : Continuous (fun h : ℝ => K*h+429*B/131072) := by fun_prop
  have hm := eventually_program ha hb hu' hnear h₁ h₂
  have hv : ∀ᶠ h : ℝ in 𝓝 0, K*h+429*B/131072 < u :=
    hc.continuousAt.tendsto.eventually_lt_const hf
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds,
    hv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with h he hh hp h1
  have hp' : 0 < h := hp
  obtain ⟨b',hb',P,hP,hpP⟩ := he
  have hg := E_le (show Feasible 4 (C (429/2048)*shape7 a h b') from
    ⟨P,hP,scale _ hpP⟩) (profile_bound hp' (show h ≤ 1 from le_of_lt h1)
      hK hb' (hr h hp' (le_of_lt h1)))
  exact (div_le_iff₀ (by positivity)).mpr (hg.trans
    (mul_le_mul_of_nonneg_right hh.le (by positivity)))

end SignBudget.Four
