module

public import RankCompetition.NR01.TransferOddRigidity

/-! A small calculus for evaluating the same rational expressions
at a root of unity and at a primitive power. The denominator is
checked at the second root, which suffices for the implication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Polynomial
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Transfer.OddPower
open RankCompetition.NR01.Odd Odd.Gon

variable {n k : ℕ} {a b x y : ℝ}

def Rel (n k : ℕ) (a b : ℝ) :=
  ∃ P Q : ℤ[X], aeval (generator n) P = (a:ℂ) * aeval (generator n) Q ∧
    aeval (generator n ^ k) P = (b:ℂ) * aeval (generator n ^ k) Q ∧
    aeval (generator n ^ k) Q ≠ 0

lemma Rel.add (h : Rel n k a b) (g : Rel n k x y) : Rel n k (a+x) (b+y) := by
  obtain ⟨P,Q,h₁,h₂,h₃⟩ := h
  obtain ⟨U,V,g₁,g₂,g₃⟩ := g
  refine ⟨P*V+U*Q,Q*V,?_,?_,by rw [map_mul];exact mul_ne_zero h₃ g₃⟩
  · rw [map_add,map_mul,map_mul,map_mul,h₁,g₁,Complex.ofReal_add];ring
  rw [map_add,map_mul,map_mul,map_mul,h₂,g₂,Complex.ofReal_add];ring

lemma Rel.neg (h : Rel n k a b) : Rel n k (-a) (-b) := by
  obtain ⟨P,Q,h₁,h₂,h₃⟩ := h
  exact ⟨-P,Q,by rw [map_neg,h₁,Complex.ofReal_neg,neg_mul],
    by rw [map_neg,h₂,Complex.ofReal_neg,neg_mul],h₃⟩

lemma Rel.sub (h : Rel n k a b) (g : Rel n k x y) : Rel n k (a-x) (b-y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

lemma Rel.mul (h : Rel n k a b) (g : Rel n k x y) : Rel n k (a*x) (b*y) := by
  obtain ⟨P,Q,h₁,h₂,h₃⟩ := h
  obtain ⟨U,V,g₁,g₂,g₃⟩ := g
  refine ⟨P*U,Q*V,?_,?_,by rw [map_mul];exact mul_ne_zero h₃ g₃⟩
  · rw [map_mul,map_mul,h₁,g₁,Complex.ofReal_mul];ring
  rw [map_mul,map_mul,h₂,g₂,Complex.ofReal_mul];ring

lemma Rel.zero (h : Rel n k a b) (hn : 0 < n) (hk : Nat.Coprime k n) (ha : a = 0) :
    b = 0 := by
  obtain ⟨P,Q,h₁,h₂,h₃⟩ := h
  have hζ : IsPrimitiveRoot (generator n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [ha,Complex.ofReal_zero,zero_mul] at h₁
  have h := primitive_relation_pow hn hζ hk P h₁
  rw [h₂] at h
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h₃)

lemma Rel.transfer (h : Rel n k a b) (g : Rel n k x y)
    (hn : 0 < n) (hk : Nat.Coprime k n) (he : a = x) : b = y :=
  sub_eq_zero.mp ((h.sub g).zero hn hk (sub_eq_zero.mpr he))

def EntryCos (n : ℕ) (x : ℝ) := ∃ z : ℂ, z ^ n = 1 ∧ z.re = -x

def value (n : ℕ) (i j : Fin n) := cos (theta n) - slack n i j

lemma entry_center (hn : Odd n) : EntryCos n (cos (theta n)) := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  exact ⟨_,is_root (mid n),(mid_cos hn).1⟩

lemma entry_value (hn : Odd n) (i j : Fin n) : EntryCos n (value n i j) := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  refine ⟨opposite i * conj (root j),?_,?_⟩
  · rw [mul_pow,opposite_power,conj_root (is_root _),one_mul]
  rw [value,slack_root hn,(mid_cos hn).1]
  ring

lemma EntryCos.not_opposite (h : EntryCos n x) (g : EntryCos n y) (hn : Odd n) :
    x ≠ -y := by
  obtain ⟨z,hz,hx⟩ := h
  obtain ⟨v,hv,hy⟩ := g
  intro he
  have h₀ : z + conj z = -(v+conj v) := by
    rw [trace_real,trace_real,hx,he,hy]
    push_cast
    ring
  have h₁ : (z+v)*(z+conj v) = 0 := by
    linear_combination z*h₀ - unit_root hn.pos hz + unit_root hn.pos hv
  have h₂ (w : ℂ) (hw : w^n = 1) (h : z+w = 0) : False := by
    rw [eq_neg_of_add_eq_zero_left h,hn.neg_pow,hw] at hz
    norm_num at hz
  exact (mul_eq_zero.mp h₁).elim (h₂ _ hv) (h₂ _ (conj_root hv))

end RankCompetition.NR01.Transfer.OddPower
