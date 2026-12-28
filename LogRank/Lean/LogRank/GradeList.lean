module

public import LogRank.GradeSafety

/-! One conditional restriction, with a uniform column support and a bound on the enlarged alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a : ℕ}
set_option exponentiation.threshold 70000

def stepCost (k : ℕ) := 2*k+1028+6

theorem select (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) (hr : r ≤ b^k)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hz : Width b C w z)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hp : spanBound P (r^2+r)) (ht : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    ∃ R : X → Square.Op Z d, (∀ x, Angle.mass (R x) ≤ 1) ∧
      Width b (C+stepCost k) (next w G) (enlarge w G z γ β R (cutScale (b^16))) ∧
      ∃ U, Counts b 1 T U ∧ Exposed w G z γ β R b P U := by
  obtain ⟨R,hR,hzero,U,hU⟩ :=
    advance w G γ β hw hγ hβ z T P (budget_rank hk hv hb hr) hp ht hu he
  refine ⟨R,hR,?_,U,fun x => ?_,fun x y hy => (hU x).2.2.2 y hy⟩
  · have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk hv hb)
    have hs := (cut_support_card (Key Z d) _).trans (budget_width hk hv hb hr)
    rw [stepCost,← Nat.add_assoc C (2*k+1028) 6]
    exact width_grow w G z γ β R _ _ hw hg h₂ hz hs hzero
  obtain ⟨hs,hne,hcost,_⟩ := hU x
  refine ⟨hs,hne,hcost.trans ?_⟩
  rw [Nat.cast_one,one_mul]
  exact budget_charge hk hv hb hr

theorem next_energy (hβ : 1 ≤ β) (hR : ∀ x, Angle.mass (R x) ≤ 1)
    (h : ∀ x, en (z' x) ≤ (β^2)^t *
      (en (enlarge w G z γ β R (cutScale (b^16)) x) + (t:ℝ) * (cutScale (b^16))^2))
    (x : X) : en (z' x) ≤ (β^2)^(t+1) *
      (en (z x) + (↑(t+1):ℝ) * (cutScale (b^16))^2) := by
  have h₁ := enlarge_bound w G z γ β R (cutScale (b^16)) x (hR x)
  change en _ ≤ en (β • z x) + _ at h₁
  rw [Square.en_factor] at h₁
  apply (h x).trans
  rw [pow_succ _ t,Nat.cast_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add (β^2),add_mul,one_mul]
  have h₂ : 1 ≤ β^2 := one_le_pow₀ hβ
  apply le_trans (add_le_add_left h₁ _)
  rw [add_assoc,add_comm ((cutScale _)^2)]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) h₂)

end LogRank.Grade
