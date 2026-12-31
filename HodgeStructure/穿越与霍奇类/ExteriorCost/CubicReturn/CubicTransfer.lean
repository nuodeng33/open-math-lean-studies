import CubicPowers

namespace CubicReturn

variable {R : Type*} [Ring R]

structure Block (g : Gauges R) (P x B : R) (a b η : ℝ) : Prop where
  idem : P*P=P
  left : P*B=0
  right : B*P=0
  tailOp : g.op B ≤ b/a
  tailTrace : g.nuc B ≤ b/a
  owner : g.op (P+B) ≤ 1
  total : g.op x ≤ 1 + η/a
  fluct : g.nuc (x-(P+B)) ≤ 2*(η/a)

theorem smallPower {g : Gauges R} {P x B : R} {a b η e L : ℝ}
    (h : Block g P x B a b η) (hb : 0 ≤ b) (he : 0 < e) (hgap : b+e ≤ a)
    (hL : 1 ≤ L) (hη : 0 ≤ η) (hu : 4*(1+L)^2*η ≤ e) :
    ∃ n : ℕ, 0<n ∧ (n:ℝ)*e ≤ (L+1)*a ∧ g.nuc (x^n-P) ≤ 2/(1+L) := by
  have ha : 0 < a := by linarith
  obtain ⟨n,hn,hk,hl,hh,hm⟩ := budget he (by linarith : e ≤ a) hL hη hu
  have ht := tail (div_nonneg hb ha.le) (div_nonneg he.le ha.le)
    (by rw [← add_div]; exact (div_le_iff₀ ha).mpr (by linarith)) (by linarith) hl
  have hd := g.gapPower (div_nonneg hη ha.le) h.total h.owner h.fluct n
  have hp := g.nucPower h.tailOp h.tailTrace hn
  have heq : x^n-P = (x^n-(P+B)^n)+B^n := by
    rw [Gauges.splitPower h.idem h.left h.right hn]
    abel
  refine ⟨n,hn,hk,?_⟩
  rw [heq]
  apply (g.nuc_add _ _).trans
  have hf := (hd.trans (deficit (div_nonneg hη ha.le) hn hh)).trans hm
  have hsum := add_le_add hf (hp.trans ht)
  rw [← add_div,one_add_one_eq_two] at hsum
  exact hsum

theorem findSmall {J : ℕ} {p : ℕ → ℝ} {L f e : ℝ}
    (hJ : 0 < J) (hu : p 1 ≤ 1) (hf : f ≤ p (2^J))
    (hf0 : 0 ≤ f) (he : 0 < e) (hL : 1 ≤ L)
    (hsize : 64*(L+1)^4 ≤ (J:ℝ)*e^2) :
    ∃ j : ℕ, j < J ∧ 4*(1+L)^2*(2*Real.sqrt (p (2^j)-p (2^(j+1)))) ≤ e := by
  obtain ⟨j,hj,hn⟩ := oneBand hJ hu hf
  have hp : 0 < 4*(1+L)^2 := by positivity
  have hd : 4*(1-f) ≤ (J:ℝ)*(e/(4*(1+L)^2))^2 := by
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hp 2)).mpr
    have hh := mul_le_mul_of_nonneg_right (show 1-f ≤ 1 by linarith) (sq_nonneg (4*(1+L)^2))
    linarith
  refine ⟨j,hj,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (bandBudget hJ hn (div_nonneg he.le hp.le) hd)

end CubicReturn
