module

public import AScalar.Half

/-! MEAN-PAIR. Every frame has an explicit one-parameter perturbation avoiding all six forbidden factors. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


open Topology Filter

lemma line_nonzero (a : ℝ) (hb : b ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, a+b*t ≠ 0 := by
  by_cases h : a = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h,zero_add]
    exact mul_ne_zero hb ht
  have hc : ContinuousAt (fun t : ℝ => a+b*t) 0 := by fun_prop
  exact (hc.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds

lemma quad_nonzero (a b : ℝ) (hc : c ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, a+b*t+c*t^2 ≠ 0 := by
  by_cases h : a = 0
  · filter_upwards [self_mem_nhdsWithin,line_nonzero b hc] with t ht hk
    rw [show a+b*t+c*t^2 = (b+c*t)*t by rw [h];ring]
    exact mul_ne_zero hk ht
  have hu : ContinuousAt (fun t : ℝ => a+b*t+c*t^2) 0 := by fun_prop
  exact (hu.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds

lemma avoid_residue (H : ℝ[X]) (a b s : ℝ) (hs : s ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, residue H (a+s*t) (b+s*t) ≠ 0 := by
  have h : 2*s^2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hs)
  let r := s*(2*a+2*b-H.coeff 5-H.coeff 6)
  filter_upwards [quad_nonzero (residue H a b) r h] with t ht
  intro he
  apply ht
  unfold r residue
  unfold residue at he
  linear_combination he

def Frame.vary (x : Frame) (t : ℝ) : Frame :=
  { x with d := x.d+t, e := x.e+t, a := x.a-t, b := x.b-t, s := x.s+t, c := x.c+t }

lemma Frame.vary_zero (x : Frame) : x.vary 0 = x := by simp [vary]

theorem Frame.nearby (x : Frame) : ∀ᶠ t in 𝓝[≠] (0:ℝ), (x.vary t).Regular := by
  filter_upwards [remove_one x.c,quad_nonzero (x.s*x.c-x.γ) (x.s+x.c) one_ne_zero,
    line_nonzero (x.a-x.d) (show (-2:ℝ) ≠ 0 by norm_num),
    line_nonzero (x.b-x.e) (show (-2:ℝ) ≠ 0 by norm_num),
    avoid_residue x.H x.d x.e 1 one_ne_zero,
    avoid_residue x.H x.a x.b (-1) (by norm_num)] with t hc hs ha hb hl hq
  simp only [vary,Regular]
  refine ⟨hc,?_,?_,?_,by simpa using hl,by simpa [sub_eq_add_neg] using hq⟩
  · intro he;apply hs;linear_combination he
  · intro he;apply ha;linear_combination he
  intro he;apply hb;linear_combination he

end
end MultiplicationBudget.AScalar
