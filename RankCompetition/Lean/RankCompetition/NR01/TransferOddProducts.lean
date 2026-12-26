module

public import RankCompetition.NR01.TransferOddPower

/-! Every equality between nonzero products of the same number
of slack entries at odd order persists after replacing each
entry by its companion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Polynomial
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Transfer.OddPower
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ}

lemma conjugate (hn : Odd n) (P Q : ℤ[X])
    (he : aeval (generator n) P = aeval (generator n) Q) :
    aeval (generator n ^ 2) P = aeval (generator n ^ 2) Q := by
  have hζ : IsPrimitiveRoot (generator n) n :=
    Complex.isPrimitiveRoot_exp n hn.pos.ne'
  have h := primitive_relation_pow hn.pos hζ (Nat.coprime_two_left.mpr hn) (P-Q)
    (by rw [map_sub,he,sub_self])
  rwa [map_sub,sub_eq_zero] at h

theorem product_transfer {I : Type*} (hn : Odd n) (S : Finset I)
    (a b c d : I → Fin n)
    (he : ∏ i ∈ S, slack n (a i) (b i) = ∏ i ∈ S, slack n (c i) (d i))
    (hz : ∏ i ∈ S, slack n (a i) (b i) ≠ 0) :
    ∏ i ∈ S, companion n (a i) (b i) = ∏ i ∈ S, companion n (c i) (d i) := by
  choose P hp hq using slack_polynomial hn
  have hu : ∏ i ∈ S, (slack n (a i) (b i) : ℂ) =
      ∏ i ∈ S, (slack n (c i) (d i) : ℂ) := by exact_mod_cast he
  have hnz : ∏ i ∈ S, (slack n (a i) (b i) : ℂ) ≠ 0 := by exact_mod_cast hz
  have ht := conjugate hn (∏ i ∈ S, P (a i) (b i)) (∏ i ∈ S, P (c i) (d i))
    (by simp only [map_prod,hp,prod_mul_distrib,prod_const,hu])
  simp only [map_prod,hq,prod_mul_distrib,prod_const,← hu] at ht
  have hh := mul_left_cancel₀ (mul_ne_zero
    (pow_ne_zero S.card (by norm_num : (-4 : ℂ) ≠ 0)) hnz) ht
  exact_mod_cast hh

lemma two_products (hn : Odd n) {a b c d x y z w : Fin n}
    (he : slack n a x * slack n b y = slack n c z * slack n d w)
    (hz : slack n a x * slack n b y ≠ 0) :
    companion n a x * companion n b y = companion n c z * companion n d w := by
  simpa [Fin.prod_univ_two] using product_transfer hn univ
    ![a,b] ![x,y] ![c,d] ![z,w] (by simpa [Fin.prod_univ_two] using he)
      (by simpa [Fin.prod_univ_two] using hz)

lemma alternatives {a b c d t : ℝ} (ht : t ≠ 0) (he : a*d = b*c)
    (hs : (t-a)*(t-d) = (t-b)*(t-c)) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  have hu : a+d = b+c := by
    apply mul_left_cancel₀ ht
    linear_combination he - hs
  have hv : (a-b)*(a-c) = 0 := by linear_combination a*hu - he
  rcases (mul_eq_zero.mp hv).imp sub_eq_zero.mp sub_eq_zero.mp with h|h
  · exact .inl ⟨h,by linarith⟩
  exact .inr ⟨h,by linarith⟩

end RankCompetition.NR01.Transfer.OddPower
