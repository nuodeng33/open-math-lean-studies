import Std

/-! Rational extraction from two powers at different scales.
The hypotheses describe the unbounded choices of the two Casimir ratios and
the actual product inequalities. They do not assume the trace bound itself. -/
namespace Kummer.Extraction

def gap (r k a b z : Rat) : Rat := z - ((2*r+2)*k+a+b)

def productBound (r k a b z u p q e : Rat) : Prop :=
  p^2 + 2*r*p*(p-1) + r^2*e + r*p*q*z ≤
    (p+r*q*k)^2 + r*(p+r*q*k)*(2*p+q*(a+b)+u)

def residual (r k a b u M : Rat) : Rat :=
  r*(M+k^2+k*(a+b+u))

theorem reduce (r k a b z u p q e M : Rat)
    (hr : 0 < r) (hk : 0 ≤ k) (hu : 0 ≤ u) (hq : 1 ≤ q)
    (he : -M*q^2 ≤ e) (h : productBound r k a b z u p q e) :
    p*q*gap r k a b z ≤ p*(2+u) + q^2*residual r k a b u M := by
  apply Rat.le_of_mul_le_mul_left (c:=r) _ hr
  have h₁ := Rat.mul_le_mul_of_nonneg_left he (Rat.pow_nonneg (n:=2) (show 0 ≤ r by grind))
  have h₂ := Rat.mul_nonneg (show 0 ≤ q by grind) (show 0 ≤ q-1 by grind)
  have h₃ := Rat.mul_nonneg (Rat.pow_nonneg (n:=2) (show 0 ≤ r by grind))
              (Rat.mul_nonneg (Rat.mul_nonneg hk hu) h₂)
  unfold gap residual
  unfold productBound at h
  grind

theorem scaled (r k a b z u p q M n : Rat)
    (hn : 1 ≤ n) (hp : 0 < p) (h₁ : n ≤ q) (h₂ : n*q ≤ p)
    (hu : 0 ≤ u) (hR : 0 ≤ residual r k a b u M)
    (h : p*q*gap r k a b z ≤ p*(2+u)+q^2*residual r k a b u M) :
    n*gap r k a b z ≤ 2+u+residual r k a b u M := by
  have hq : 0 < q := by grind
  apply Rat.le_of_mul_le_mul_left (c:=p*q) _ (Rat.mul_pos hp hq)
  have _hA := Rat.mul_nonneg (show 0 ≤ q-n by grind) (Rat.mul_nonneg
                 (show 0 ≤ p by grind) (show 0 ≤ 2+u by grind))
  have _hB := Rat.mul_nonneg (show 0 ≤ p-n*q by grind) (Rat.mul_nonneg
                 (show 0 ≤ q by grind) hR)
  have _hC := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ n by grind)
  grind

def scalable (r k a b z u M : Rat) : Prop :=
  ∀ n : Rat, 1 ≤ n → ∃ p q e : Rat, 0 < p ∧ n ≤ q ∧ n*q ≤ p ∧
    -M*q^2 ≤ e ∧ productBound r k a b z u p q e

theorem nonnegativeDiv (x y : Rat) (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x/y := by
  apply Rat.le_of_mul_le_mul_right _ hy
  rw [Rat.div_mul_cancel (by grind)]
  grind

def weight1 (γ d : Rat) := γ*d^2*(d^2+1)
def weight2 (α β d : Rat) := α*d^2+β*d

theorem choose (α β γ n : Rat) (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (hn : 1 ≤ n) :
    ∃ d : Int, 1 ≤ (d:Rat) ∧ 0 < weight1 γ d ∧ n ≤ weight2 α β d ∧
      n*(weight2 α β d) ≤ weight1 γ d := by
  let D := (1+n/α+n*(α+β)/γ).ceil
  let d : Rat := D
  have hh : 1+n/α+n*(α+β)/γ ≤ d := Rat.le_ceil
  have h₁ := nonnegativeDiv n α (by grind) hα
  have hn' : 0 ≤ n := by grind
  have h₂ := nonnegativeDiv (n*(α+β)) γ (Rat.mul_nonneg hn' (by grind)) hγ
  have hd : 1 ≤ d := by grind
  have dd := Rat.mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ d-1 by grind)
  have dd1 : 0 < d^2 := by grind
  have dd2 : 0 ≤ d^2 := by grind
  have hl := Rat.mul_le_mul_of_nonneg_right (show n/α ≤ d^2 by grind)
                  (show 0 ≤ α by grind)
  rw [Rat.div_mul_cancel (by grind)] at hl
  have hu := Rat.mul_le_mul_of_nonneg_right (show n*(α+β)/γ ≤ d^2+1 by grind)
                  (show 0 ≤ γ by grind)
  rw [Rat.div_mul_cancel (by grind)] at hu
  have hβ' := Rat.mul_nonneg hβ (show 0 ≤ d by grind)
  have hz := Rat.mul_le_mul_of_nonneg_right hu dd2
  have hx := Rat.mul_nonneg (Rat.mul_nonneg hn' hβ) dd
  refine ⟨D,hd,?_,?_,?_⟩
  · exact Rat.mul_pos (Rat.mul_pos hγ dd1) (show 0 < d^2 + 1 by grind)
  · change n ≤ α*d^2+β*d
    grind
  · change n*(α*d^2+β*d) ≤ γ*d^2*(d^2+1)
    grind

theorem budget (α β J d e : Rat) (hα : 0 < α) (hβ : 0 ≤ β)
    (hJ : 0 ≤ J) (hd : 1 ≤ d) (he : -J*d^4 ≤ e) :
    -(J/(α^2))*(weight2 α β d)^2 ≤ e := by
  have ha : 0 < α^2 := by have := Rat.mul_pos hα hα; grind
  have hm := nonnegativeDiv J (α^2) hJ ha
  have m := Rat.div_mul_cancel (a:=J) (show α^2 ≠ 0 by grind)
  have hm' := congrArg (fun x => x*d^4) m
  have h₁ := Rat.mul_nonneg (show 0 ≤ α by grind) (Rat.pow_nonneg (n:=2) (show 0 ≤ d by grind))
  have h₂ := Rat.mul_nonneg hβ (show 0 ≤ d by grind)
  have hz := Rat.mul_nonneg hm (Rat.mul_nonneg h₂ (show 0 ≤ 2*α*d^2+β*d by grind))
  unfold weight2
  grind

theorem independent (r k a b z u M : Rat)
    (hr : 0 < r) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hM : 0 ≤ M) (h : scalable r k a b z u M) :
    gap r k a b z ≤ 0 := by
  have hR : 0 ≤ residual r k a b u M := by
    unfold residual
    exact Rat.mul_nonneg (by grind)
      (Rat.add_nonneg (Rat.add_nonneg hM (Rat.pow_nonneg hk)) (Rat.mul_nonneg hk (by grind)))
  by_cases e0 : gap r k a b z ≤ 0
  · exact e0
  have hg := Rat.not_le.mp e0
  let B := 2+u+residual r k a b u M
  let n := 1+B/gap r k a b z
  have hmul := Rat.div_mul_cancel (a:=B) (show gap r k a b z ≠ 0 by grind)
  have hrhs : 0 ≤ B/gap r k a b z := by
    apply Rat.le_of_mul_le_mul_right _ hg
    rw [hmul]
    unfold B
    grind
  have hn : 1 ≤ n := by unfold n; grind
  obtain ⟨p,q,e,hp,hq,hpq,he,hbnd⟩ := h n hn
  have hbd := reduce r k a b z u p q e M hr hk hu (by grind) he hbnd
  have hs : n*gap r k a b z ≤ B := scaled r k a b z u p q M n hn hp hq hpq hu hR hbd
  unfold n at hs
  grind

theorem profileIndependent (r k a b z u α β γ J : Rat)
    (hr : 0 < r) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hJ : 0 ≤ J) (h : ∀ d : Int, 1 ≤ (d:Rat) →
      ∃ e : Rat, -J*(d:Rat)^4 ≤ e ∧
        productBound r k a b z u (weight1 γ d) (weight2 α β d) e) :
    gap r k a b z ≤ 0 := by
  have ha2 : 0 < α^2 := by have := Rat.mul_pos hα hα; grind
  apply independent r k a b z u (J/α^2) hr hk ha hb hu (nonnegativeDiv J _ hJ ha2)
  intro n hn
  obtain ⟨d,hd,hp,hq,hpq⟩ := choose α β γ n hα hβ hγ hn
  obtain ⟨e,he,hf⟩ := h d hd
  exact ⟨weight1 γ d, weight2 α β d, e, hp, hq, hpq, budget α β J d e hα hβ hJ hd he, hf⟩

theorem additive (r k a b z l c d w : Rat) :
    gap r (k+l) (a+c) (b+d) (z+w) = gap r k a b z + gap r l c d w := by
  unfold gap
  grind

theorem shared (r c : Rat) (hr : 0 < r) :
    r * gap r (c/r) c c (22*(c/r)) = (20-4*r)*c := by
  have h := Rat.div_mul_cancel (a:=c) (show r ≠ 0 by grind)
  unfold gap
  grind

theorem forced (r c Δ Δ₀ : Rat) (hr : 0 < r) (hc : 0 ≤ c)
    (hΔ : 0 < Δ) (h0 : Δ₀ ≤ 0)
    (he : Δ = Δ₀ + gap r (c/r) c c (22*(c/r))) :
    r < 5 ∧ 0 < c ∧ r*Δ ≤ (20-4*r)*c := by
  have h := shared r c hr
  have h1 := Rat.mul_pos hr hΔ
  have h2 := Rat.mul_nonneg (show 0 ≤ r by grind) (show 0 ≤ -Δ₀ by grind)
  have hm := congrArg (fun x => r*x) he
  have h3 : r*Δ ≤ (20-4*r)*c := by grind
  refine ⟨?_,?_,h3⟩
  · by_cases h4 : r < 5
    · exact h4
    · have h5 := Rat.mul_nonneg (show 0 ≤ 4*r-20 by grind) hc
      grind
  · by_cases h4 : 0 < c
    · exact h4
    · have h5 : c=0 := by grind
      grind

#print axioms reduce
#print axioms scaled
#print axioms nonnegativeDiv
#print axioms choose
#print axioms budget
#print axioms independent
#print axioms profileIndependent
#print axioms additive
#print axioms shared
#print axioms forced
end Kummer.Extraction
