module

public import SignBudget.LagNormalize

@[expose] public section

/-!
# Gap amplification with overhead quadratic in a second logarithm

Take a gap of size at least `2^(-L)`. The index `b` is any upper
bound on the base-two logarithm of `L+1`, and `p` bounds the base-two
logarithm of `16*(4*b+18)^2`.
-/

set_option autoImplicit false
open Polynomial Set
noncomputable section
namespace SignBudget.Lag

variable {r L t k m : ℕ} {x δ : ℝ} {U : Poly} {S : Pool}

theorem Trigger.last (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) (hu : Good r L 0 x U) :
    |x| * U.eval x / 16 ∈ Icc (((2:ℝ)^9)⁻¹) 1 := by
  obtain ⟨h₁,h₂⟩ := hh.good_bounds hc hx hu
  rw [ratio,pow_zero] at h₁
  rw [ratio] at h₂
  constructor
  · linarith [hh.lo,mul_le_mul_of_nonneg_left h₁ (abs_nonneg x)]
  · linarith [hh.hi,mul_le_mul_of_nonneg_left h₂ (abs_nonneg x)]

def Entire (r L k : ℕ) (U : Poly) : Prop :=
  ∀ x, Band L x → Good r L k x U

theorem Entire.descend (hu : Entire r L (k+1) U)
    (hc : weight r*(32*(L+1:ℝ)) ≤ 1) :
    Entire r L k (nextInv r L k U) := by
  intro x hx
  obtain ⟨t,ht⟩ := first_trigger hc hx
  exact ht.next (trigger_guard hc) hx.upper (hu x hx)

theorem Entire.output (hu : Entire r L 0 U) (hc : weight r*(32*(L+1:ℝ)) ≤ 1)
    (hd : ((2:ℝ)^L)⁻¹ ≤ δ) :
    Moves (C (1/16)*(X*U)) δ ((2:ℝ)^9)⁻¹ := by
  intro x hx
  have hp : 0 ≤ x := le_trans (by positivity : (0:ℝ) ≤ (2^L)⁻¹) (hd.trans hx.1)
  have hb : Band L x := by
    constructor <;> rw [abs_of_nonneg hp]
    · exact hd.trans hx.1
    · exact hx.2
  have hb' : Band L (-x) := by
    exact ⟨by rw [abs_neg]; exact hb.lower,by rw [abs_neg]; exact hb.upper⟩
  obtain ⟨t,ht⟩ := first_trigger hc hb
  obtain ⟨u,ht'⟩ := first_trigger hc hb'
  have hp₁ := ht.last (trigger_guard hc) hb.upper (hu x hb)
  have hp₂ := ht'.last (trigger_guard hc) hb'.upper (hu (-x) hb')
  rw [abs_of_nonneg hp] at hp₁
  rw [abs_neg,abs_of_nonneg hp] at hp₂
  simp only [eval_mul,eval_C,eval_X]
  rw [show 1/16*(x*U.eval x) = x*U.eval x/16 by ring,
    show -(1/16*(-x*U.eval (-x))) = x*U.eval (-x)/16 by ring]
  exact ⟨hp₁,hp₂⟩

theorem descend_all (k : ℕ) (hd : ((2:ℝ)^L)⁻¹ ≤ δ)
    (hc : weight r*(32*(L+1:ℝ)) ≤ 1)
    (hs : Built m S) (hbs : ∀ j, polyB r L j ∈ S)
    (hU : U ∈ S) (hu : Entire r L k U) :
    ∃ P, Feasible (m+4*k^2+49*k+1) P ∧ Moves P δ ((2:ℝ)^9)⁻¹ := by
  induction k generalizing m S U with
  | zero =>
    have hg := hs.gate hs.x_mem hU
    refine ⟨_,?_,hu.output hc hd⟩
    rw [show m+4*0^2+49*0+1=m+1 by omega]
    exact ⟨_,hg,scale (1/16) (made _ _ _)⟩
  | succ k ih =>
    have hg := hs.gate hU hU
    obtain ⟨T,ht,hsub,hv⟩ := normalize_built hg
      (old (hbs k) _ _) (made S U U) (budget k)
    have hbt : ∀ j, polyB r L j ∈ T := fun j => hsub (old (hbs j) _ _)
    rw [show m+4*(k+1)^2+49*(k+1)+1 =
        m+1+4*budget k+4*k^2+49*k+1 by unfold budget; ring]
    exact ih ht hbt hv (hu.descend hc)

theorem all_scales (L r p : ℕ) (hd : ((2:ℝ)^L)⁻¹ ≤ δ)
    (hc : weight r*(32*(L+1:ℝ)) ≤ 1) (hp : 16*(r+2)^2 ≤ 2^p) :
    ∃ P, Feasible (L+4*p^2+57*p+54) P ∧ Moves P δ ((2:ℝ)^9)⁻¹ := by
  obtain ⟨S,hs⟩ := circuit_built r L
  obtain ⟨T,ht,hsub,hu⟩ :=
    normalize_built hs.cost (hs.memB p) (hs.memA p) (budget p)
  have he : Entire r L p (firstInv r L p) := by
    intro x hx
    obtain ⟨t,hh⟩ := first_trigger hc hx
    exact hh.first (trigger_guard hc) hx.upper hp
  rw [show L+4*p^2+57*p+54 = L+1+4*budget p+4*p^2+49*p+1 by
    unfold budget; ring]
  exact descend_all p hd hc ht (fun j => hsub (hs.memB j)) hu he

end SignBudget.Lag

namespace SignBudget

/-- An odd amplifier built with unrestricted real linear combinations.
Each step of the memory recurrence uses one non-scalar product. -/
theorem gap_lagged (L b p : ℕ) {δ : ℝ}
    (hd : ((2:ℝ)^L)⁻¹ ≤ δ) (hb : L+1 ≤ 2^b)
    (hp : 16*(4*b+18)^2 ≤ 2^p) :
    ∃ P, Feasible (L+4*p^2+57*p+54) P ∧ Moves P δ ((2:ℝ)^9)⁻¹ :=
  Lag.all_scales L (4*b+16) p hd (Lag.weight_small hb) hp

/-- A fully specified budget with two nested ceiling logarithms. -/
theorem gap_lagged_clog (L : ℕ) {δ : ℝ} (hd : ((2:ℝ)^L)⁻¹ ≤ δ) :
    let b := Nat.clog 2 (L+1)
    let p := Nat.clog 2 (16*(4*b+18)^2)
    ∃ P, Feasible (L+4*p^2+57*p+54) P ∧ Moves P δ ((2:ℝ)^9)⁻¹ :=
  gap_lagged L _ _ hd (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

end SignBudget
