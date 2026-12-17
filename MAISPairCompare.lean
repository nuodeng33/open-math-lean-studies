module

public import MAISPairMidpoint
public import MAISBalancedScale

@[expose] public section

/-! Once an opposite pair is localized, its minimum and the equality case. -/
open Set MeasureTheory
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section
namespace Block

variable {s : ℝ} (p : Block)

def first (x y : ℝ) := cost x (p.w^2*x-p.g*y+p.b)
def last (x y : ℝ) := cost x (p.r^2*x-p.g*y+p.c)
def price (s : ℝ) := pairExpectation s (tiedLoss p.w (-p.r) p.b p.c)

theorem last_cont : Continuous (Function.uncurry p.last) := by
  unfold Function.uncurry last cost relu
  fun_prop

theorem last_integral (hs : 0 < s) (hs' : s < 1) :
    (∫ x, p.last (x 0) (x 1) ∂inputLaw 2 s) = ∫ x, p.last (x 1) (x 0) ∂inputLaw 2 s := by
  rw [← pair_two hs hs' 0 1 (by decide) _ p.last_cont,
      ← pair_two hs hs' 1 0 (by decide) _ p.last_cont]

theorem price_split (hs : 0 < s) (hs' : s < 1) :
    p.price s = (∫ x, p.first (x 0) (x 1) ∂inputLaw 2 s) +
      ∫ x, p.last (x 0) (x 1) ∂inputLaw 2 s := by
  unfold price
  rw [pair_two hs hs' 0 1 (by decide) _
    (by unfold Function.uncurry tiedLoss relu; fun_prop), p.last_integral hs hs',
    ← integral_add (input_integrable hs.le hs'.le (by unfold first cost relu; fun_prop))
      (input_integrable hs.le hs'.le (by unfold last cost relu; fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  unfold tiedLoss first last cost g
  ring_nf

theorem gap_identity (hs : 0 < s) (hs' : s < 1) :
    pairExpectation s p.gap = p.price s - balanced s p.M p.B p.B := by
  have hm : 0 ≤ p.M := by unfold M; positivity
  rw [p.price_split hs hs', balanced_rows hs hs' hm, row_two hs hs' _ _ 0 1 (by decide),
    pair_two hs hs' 0 1 (by decide) _ p.gap_cont]
  have hf : Integrable (fun x => p.first (x 0) (x 1)) (inputLaw 2 s) :=
    input_integrable hs.le hs'.le (by unfold first cost relu; fun_prop)
  have hg : Integrable (fun x => p.last (x 0) (x 1)) (inputLaw 2 s) :=
    input_integrable hs.le hs'.le (by unfold last cost relu; fun_prop)
  have hh : Integrable (fun x => rowErr p.M p.B (x 0) (x 1)) (inputLaw 2 s) :=
    input_integrable hs.le hs'.le (by unfold rowErr relu; fun_prop)
  rw [← integral_add hf hg, ← integral_add hh hh, ← integral_sub (by exact hf.add hg) (by exact hh.add hh)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [gap,first,last,cost,rowErr,two_mul]

variable {p : Block}

theorem Good.optimum (h : p.Good) (hs : 1/2 < s) (hs' : s < 1) (hq : 1-s < 1/8192) :
    B₂ s (optRoot s) ≤ p.price s ∧
    (p.price s = B₂ s (optRoot s) → p.w = p.r ∧ p.w^2 = scale s (optRoot s) ∧
      p.b = p.w^2*optRoot s ∧ p.c = p.w^2*optRoot s) := by
  have h₀ : 0 < s := by linarith
  have hc : 0 < s*(1-s)/256-12*(1-s)^2 := by
    rw [show s*(1-s)/256-12*(1-s)^2 = (1-s)*(s/256-12*(1-s)) by ring]
    exact mul_pos (sub_pos.mpr hs') (by linarith)
  have he := h.expectation hs hs'
  rw [p.gap_identity h₀ hs'] at he
  obtain ⟨ha,hk⟩ := optRoot_spec h₀ hs'
  obtain ⟨hl,hk'⟩ := balanced_opt h₀ hs' ha hk (by linarith [h.mlo] : 0 ≤ p.M) p.B p.B
  constructor
  · linarith only [hl,he,mul_nonneg hc.le p.E_nonneg]
  intro hprice
  have hz : p.E = 0 := by
    by_contra hz
    linarith only [he,hl,hprice,mul_pos hc (p.E_nonneg.lt_of_ne (Ne.symm hz))]
  have hbal := hk'.mp (by rw [hz] at he; linarith)
  unfold E at hz
  have hu : p.u = 0 := by nlinarith [sq_nonneg p.v]
  have hv : p.v = 0 := by nlinarith [sq_nonneg p.u]
  unfold u at hu
  unfold v at hv
  have hw : p.w = p.r := by nlinarith [h.w,h.r]
  have hb : p.b = p.c := by linarith
  have hm : p.M = p.w^2 := by unfold M; rw [hw]; ring
  rw [hm,show p.B = p.c by unfold B; linarith] at hbal
  exact ⟨hw,hbal.1,hb.trans hbal.2.1,hbal.2.1⟩

#print axioms Good.optimum
end Block

end
end MAIS.AlignmentFrontier.Tied.Pair
