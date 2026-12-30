import BalanceDual

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

omit [Fintype I] in
theorem productBond {i j : I} :
    bond s (fun k => s k * t k) i j =
    (t i-t j)*(s i * (-s j))/(s i-s j) := by
  unfold bond
  congr 1
  ring

omit [Fintype I] in
theorem edgeBound {a b x c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c)
    (hd : x ≤ 2) (hs : x = 0 ∨ a-b ≤ 2+c) :
    x*(a * (-b))/(a-b) ≤ 1+c/2 := by
  rcases hs with rfl|hs
  · rw [zero_mul,zero_div]
    positivity
  have h := sub_pos.mpr (lt_trans hb ha)
  calc
    _ ≤ 2*(a * (-b))/(a-b) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (mul_pos ha (neg_pos.mpr hb)).le) h.le
    _ ≤ (a-b)/2 := by rw [div_le_iff₀ h]; nlinarith [sq_nonneg (a+b)]
    _ ≤ _ := by linarith

omit [Fintype I] in
theorem edgeExact {a b x c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c)
    (hd : x ≤ 2) (hs : x = 0 ∨ a-b ≤ 2+c)
    (he : x*(a * (-b))/(a-b) = 1+c/2) :
    x = 2 ∧ a = 1+c/2 ∧ b = -(1+c/2) := by
  have h := sub_pos.mpr (lt_trans hb ha)
  have hn : x ≠ 0 := by
    intro hx
    rw [hx,zero_mul,zero_div] at he
    linarith
  have hs' := hs.resolve_left hn
  have hk : 2*(a * (-b))/(a-b) ≤ 1+c/2 :=
    edgeBound ha hb hc le_rfl (Or.inr hs')
  have hx : x=2 := by
    apply le_antisymm hd
    by_contra! hlt
    have hf := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt
      (mul_pos ha (neg_pos.mpr hb))) h
    exact hf.not_ge (hk.trans he.ge)
  rw [hx,div_eq_iff h.ne'] at he
  have hn' : 0 ≤ (2+c-(a-b))*(a-b) := mul_nonneg (by linarith) h.le
  have h0 : (a+b)^2 = 0 := by nlinarith [sq_nonneg (a+b)]
  have hsum : a+b=0 := sq_eq_zero_iff.mp h0
  have heq : a-b=2+c := by
    apply le_antisymm hs'
    by_contra! hh
    have hp := mul_pos (sub_pos.mpr hh) h
    nlinarith
  exact ⟨hx,by linarith,by linarith⟩

def twoRow (E : I → I → Prop) (s t : I → ℝ) (c : ℝ) :=
  ∀ i j, E i j → t i-t j ≤ 2 ∧ (t i-t j = 0 ∨ s i-s j ≤ 2+c)

theorem saturate (hp : bipolar E s) (hw : ∑ i, w i = 1)
    (hm : stable E (fun i => w i * s i))
    {c : ℝ} (hc : 0 < c) (hb : twoRow E s t c)
    (ht : 1+c/2 ≤ ∑ i, w i * (s i*t i)) (i j : I) (hij : E i j) :
    t i-t j=2 ∧ s i=1+c/2 ∧ s j=-(1+c/2) := by
  have hu (a b : I) (he : E a b) : bond s (fun k => s k*t k) a b ≤ 1+c/2 := by
    rw [productBond]
    exact edgeBound (hp.2 _ _ he).1 (hp.2 _ _ he).2 hc (hb _ _ he).1 (hb _ _ he).2
  apply edgeExact (hp.2 _ _ hij).1 (hp.2 _ _ hij).2 hc (hb _ _ hij).1 (hb _ _ hij).2
  rw [← productBond]
  exact exposed hp hw hm hu ht i j hij

end
end JointSlope
