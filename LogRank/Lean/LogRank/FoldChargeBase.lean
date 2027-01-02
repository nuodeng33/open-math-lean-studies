module

public import LogRank.FoldSum

/-! Track the mass and energy of a union sharing one copy of the initial alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Matrix Jet Grade
open scoped Classical

open Compression

variable {Z X V I : Type} [Fintype Z] [Fintype V] [Fintype I]
    {w : Z → ℕ} {z : X → Z → ℝ} {u : V → ℕ} {v : I → ℕ}
    {p : X → V → ℝ} {q : X → I → ℝ}
    {G B c b K j t l : ℕ} {β : ℝ}

def Charge (w : Z → ℕ) (z : X → Z → ℝ) (u : V → ℕ) (p : X → V → ℝ)
    (G B c b K j : ℕ) (β : ℝ) (t : ℕ) : Prop :=
  RangeOK u G ∧ (∑ a, letterMass B c u p a) ≤ ((t:ℝ)+1)/2 ∧
    (∀ x, en (WeightToll.bill b G u (p x)) ≤ (β^2)^j *
      (en (WeightToll.bill b G w (z x)) + (t:ℝ)*((j:ℝ)*((b:ℝ)^2*(K:ℝ)^4001))))

omit [Fintype V] in
private theorem mass_shift (hb : 2 ≤ B) (hu : RangeOK u G)
    (a : V) (p : X → V → ℝ) (c l : ℕ) :
    letterMass B (c+l) u p a ≤ ((B:ℝ)^l)⁻¹ * letterMass B c u p a := by
  by_cases h : Active p a
  · rw [letterMass,letterMass,ite_eq_left h,ite_eq_left h,← mul_inv,← pow_add]
    have h₁ : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
    have ht : l + c*u a ≤ (c+l)*u a := by
      rw [Nat.add_mul,add_comm l]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (hu a).1) _
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h₁ ht)
  simp [letterMass,h]

theorem Charge.width (h : Charge w z u p G B c b K j β t) (hb : 2 ≤ B)
    (ht : t+1 ≤ B^l) : Width B (c+l) u p := by
  unfold Width
  apply (sum_le_sum (fun a _ => mass_shift hb h.1 a p c l)).trans
  rw [← Finset.mul_sum,inv_mul_le_iff₀ (by positivity)]
  have hh : (t:ℝ)+1 ≤ (B:ℝ)^l := by exact_mod_cast ht
  exact h.2.1.trans (by linarith only [hh])

theorem bill_scale (b G j : ℕ) (β : ℝ) (w : Z → ℕ) (z : Z → ℝ) :
    en (WeightToll.bill b G w (β^j • z)) = (β^2)^j * en (WeightToll.bill b G w z) := by
  have he : WeightToll.bill b G w (β^j • z) = β^j • WeightToll.bill b G w z := by
    funext a
    simp only [Pi.smul_apply,smul_eq_mul,WeightToll.bill,mul_left_comm]
  rw [he,Square.en_factor,← pow_mul,← pow_mul,mul_comm j 2]

theorem Charge.initial (hw : RangeOK w G) (hz : Width B c w z) (hb : 2 ≤ B) (l : ℕ) :
    Charge w z w (β^j • z) G B (c+l) b K j β 0 := by
  have hh : Charge w z w (β^j • z) G B c b K j β 0 := by
    refine ⟨hw,?_,?_⟩
    · simpa only [Nat.cast_zero,zero_add] using
        (show (∑ a, letterMass B c w (β^j • z) a) ≤ 1/2 from hz.smul _)
    intro x
    rw [Pi.smul_apply,bill_scale,Nat.cast_zero,zero_mul,add_zero]
  refine ⟨hw,?_,hh.2.2⟩
  rw [Nat.cast_zero,zero_add]
  exact hh.width hb (show 0 < B^l by positivity)

end LogRank.Fold
