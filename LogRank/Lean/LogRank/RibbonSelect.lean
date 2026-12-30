module

public import LogRank.RibbonClean
public import LogRank.RibbonCounts

/-! Choose a single residual test using the intrinsic rank of the
quadratic list. Only the price of a conditional restriction changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Matrix Real

open Jet Moment Rounds Compression Grade
open scoped Classical
variable {X Y Z I V : Type} {b k j m r d C G e : ℕ} [Fintype Z] [Fintype I] [Fintype V]
    {z : X → Z → ℝ} {z' : X → V → ℝ} {w : Z → ℕ} {u : V → ℕ}
    {γ β S : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {T U : X → Finset Y}

theorem width (hb : 2 ≤ b) (hr : r ≤ b^k) :
    Jet.SharpCross.cutWidth (r^2+r) (b^16) ≤ b^(2*k+1028) := by
  have ha := Nat.mul_le_mul hb (quadratic_width hb hr)
  unfold Jet.SharpCross.cutWidth
  apply (Nat.mul_le_mul_right _ ha).trans
  rw [← pow_succ',← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem charge (hb : 2 ≤ b) (hk : 2*k+2 ≤ b) (hr : r ≤ b^k) :
    1 + (↑(b^16):ℝ)^8 * log ((↑(r^2+r):ℝ)+1) ≤ (b:ℝ)^131 := by
  have hlog := log_polynomial hb hk (by omega) (quadratic_width hb hr)
  rw [Nat.cast_add,Nat.cast_one] at hlog
  have hp : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog
    (by positivity : (0:ℝ) ≤ (↑(b^16):ℝ)^8)))
  rw [Nat.cast_pow,← pow_mul,← pow_add,show 16*8+2 = 130 by decide,
    pow_succ (b:ℝ) 130]
  have he := one_le_pow₀ (n := 130) (b_one hb)
  linarith only [he,mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (b:ℝ)^130)]

theorem select_ready (hb : 32 ≤ b) (hk : 2*k+2 ≤ b) (he : 2*k+2 ≤ 16*e)
    (ht : 2^(8192*(e+3)) ≤ b^16) (hr : r ≤ b^k)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hz : Width b C w z)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (hz₀ : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    ∃ R : X → Square.Op Z d, (∀ x, Angle.mass (R x) ≤ 1) ∧
      Width b (C+stepCost k) (next w G) (enlarge w G z γ β R (Jet.SharpCross.cutScale (b^16))) ∧
      ∃ U, Counts b 1 T U ∧ Exposed w G z γ β R (Jet.SharpCross.cutScale (b^16)) b P U := by
  have h₂ : 2 ≤ b := by omega
  have hspan : r^2+r ≤ (b^16)^e := by
    rw [← pow_mul]
    exact ((Nat.le_succ _).trans (quadratic_width h₂ hr)).trans
      (Nat.pow_le_pow_right (by omega) he)
  obtain ⟨R,hR,hzero,U,hU⟩ :=
    Grade.SharpCross.advance w G γ β hw hγ hβ z T P hspan ht hp hT hu hz₀
  refine ⟨R,hR,?_,U,fun x => ?_,fun x y hy => (hU x).2.2.2 y hy⟩
  · have hs := (cut_support_card (Key Z d) _).trans (width h₂ hr)
    rw [stepCost,← Nat.add_assoc C (2*k+1028) 6]
    exact width_grow w G z γ β R _ _ hw hg h₂ hz hs hzero
  obtain ⟨hs,hne,hcost,_⟩ := hU x
  refine ⟨hs,hne,hcost.trans ?_⟩
  rw [Nat.cast_one,one_mul]
  exact charge h₂ hk hr

end LogRank.Ribbon
