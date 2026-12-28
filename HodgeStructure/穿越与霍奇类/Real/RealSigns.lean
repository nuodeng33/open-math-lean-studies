import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Basic.Real.Basic

/-! The two Descartes counts for a sparse polynomial and its reflection.
We allow missing terms, provided the ambient exponents alternate in parity. -/
open Polynomial Finset SignType
namespace OrderWindow

private theorem mirror_data (P Q : Polynomial ℝ)
    (hq : ∀ k, Q.coeff k = (-1 : ℝ)^k * P.coeff k) :
    Q.support = P.support ∧ Q.natDegree = P.natDegree ∧
      Q.leadingCoeff = (-1 : ℝ)^P.natDegree * P.leadingCoeff := by
  have hs : Q.support = P.support := by
    ext k
    simp [mem_support_iff, hq]
  have hd : Q.natDegree = P.natDegree := by
    simp only [natDegree, degree, hs]
  exact ⟨hs, hd, by rw [leadingCoeff, hd, hq]; rfl⟩

private theorem no_double_change {a b : ℕ} {x y : ℝ} (hx : x ≠ 0)
    (hab : a%2 ≠ b%2) (h : sign x = -sign y) :
    sign ((-1 : ℝ)^a * x) ≠ -sign ((-1 : ℝ)^b * y) := by
  have hne : sign x ≠ sign y := by
    intro he
    rw [← he] at h
    exact sign_ne_zero.mpr hx (SignType.self_eq_neg_iff.mp h)
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b]
  rcases Nat.mod_two_eq_zero_or_one a with ha|ha
  · have hb : b%2 = 1 := by omega
    simpa only [ha,hb,pow_zero,pow_one,one_mul,neg_one_mul,Left.sign_neg,neg_neg] using hne
  · have hb : b%2 = 0 := by omega
    rw [ha,hb,pow_one,pow_zero,neg_one_mul,one_mul,Left.sign_neg]
    intro he
    apply hne
    simpa only [neg_neg] using congrArg Neg.neg he

/-- If the two largest supported exponents have opposite parity, their
transition contributes at most one sign change in the two polynomials. -/
private theorem pair_step (P Q : Polynomial ℝ) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hm : Q.leadingCoeff = (-1 : ℝ)^P.natDegree * P.leadingCoeff)
    (he : Q.eraseLead.leadingCoeff =
      (-1 : ℝ)^P.eraseLead.natDegree * P.eraseLead.leadingCoeff)
    (ha : P.natDegree%2 ≠ P.eraseLead.natDegree%2) :
    P.signVariations + Q.signVariations ≤
      P.eraseLead.signVariations + Q.eraseLead.signVariations + 1 := by
  by_cases h : sign P.leadingCoeff = -sign P.eraseLead.leadingCoeff
  · have hq' : sign Q.leadingCoeff ≠ -sign Q.eraseLead.leadingCoeff := by
      rw [hm,he]
      exact no_double_change (leadingCoeff_ne_zero.mpr hp) ha h
    have hle := signVariations_le_eraseLead_succ P
    rw [signVariations_eq_eraseLead_add_ite hq, ite_eq_right hq']
    omega
  · have hle := signVariations_le_eraseLead_succ Q
    rw [signVariations_eq_eraseLead_add_ite hp, ite_eq_right h]
    omega

/-- On an ambient set of exponents alternating in parity, reflection gives a
joint bound even when the polynomial omits some of the allowed exponents. -/
theorem sign_bound {S : Finset ℕ}
    (alt : ∀ a ∈ S, ∀ b ∈ S, a < b →
      (∀ c ∈ S, a < c → c < b → False) → a%2 ≠ b%2)
    (P Q : Polynomial ℝ) (hp : P ≠ 0) (hs : P.support ⊆ S)
    (hq : ∀ k, Q.coeff k = (-1 : ℝ)^k * P.coeff k) :
    P.signVariations + Q.signVariations < S.card := by
  obtain ⟨hsup,hd,hm⟩ := mirror_data P Q hq
  have hQ : Q ≠ 0 := by
    rw [← nonempty_support_iff,hsup]
    exact nonempty_support_iff.mpr hp
  have htop := hs (natDegree_mem_support_of_ne_zero hp)
  have he : ∀ k, Q.eraseLead.coeff k = (-1 : ℝ)^k * P.eraseLead.coeff k := by
    intro k
    rw [eraseLead_coeff,eraseLead_coeff,hd,hq]
    split <;> simp
  by_cases hz : P.eraseLead = 0
  · have hz' : Q.eraseLead = 0 := by
      ext k
      rw [he,hz,coeff_zero,mul_zero]
    rw [signVariations_eq_eraseLead_add_ite hp, signVariations_eq_eraseLead_add_ite hQ]
    simpa [hz,hz',hp,hQ] using (card_pos.mpr ⟨_,htop⟩)
  have hlt := P.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right hz
  let T := S.filter fun i => i ≤ P.eraseLead.natDegree
  have hTS : T ⊆ S := filter_subset _ _
  have ht : P.natDegree ∉ T := fun h => hlt.not_ge (mem_filter.mp h).2
  have hbelow : P.eraseLead.support ⊆ T := by
    intro k hk
    refine mem_filter.mpr ⟨?_, le_natDegree_of_mem_supp k hk⟩
    rw [eraseLead_support] at hk
    exact hs (mem_erase.mp hk).2
  have hprefix : ∀ a ∈ T, ∀ b ∈ T, a < b →
      (∀ c ∈ T, a < c → c < b → False) → a%2 ≠ b%2 := by
    intro a ha b hb hab hgap
    refine alt a (hTS ha) b (hTS hb) hab ?_
    intro c hc hac hcb
    exact hgap c (mem_filter.mpr ⟨hc,hcb.le.trans (mem_filter.mp hb).2⟩) hac hcb
  have ih := sign_bound hprefix P.eraseLead Q.eraseLead hz hbelow he
  by_cases hgap : ∃ c ∈ S, P.eraseLead.natDegree < c ∧ c < P.natDegree
  · obtain ⟨c,hc,hc₁,hc₂⟩ := hgap
    have hct : c ∉ T := fun h => hc₁.not_ge (mem_filter.mp h).2
    have hcard : T.card + 1 < S.card := by
      rw [← card_insert_of_notMem hct]
      apply card_lt_card
      refine ⟨insert_subset hc hTS, fun h => ?_⟩
      exact (mem_insert.mp (h htop)).elim hc₂.ne' ht
    have h₁ := signVariations_le_eraseLead_succ P
    have h₂ := signVariations_le_eraseLead_succ Q
    omega
  · have hcard : T.card < S.card := card_lt_card ⟨hTS,fun h => ht (h htop)⟩
    have hnext := hTS (hbelow (natDegree_mem_support_of_ne_zero hz))
    have ha := alt _ hnext _ htop hlt (fun c hc h₁ h₂ => hgap ⟨c,hc,h₁,h₂⟩)
    have hstep := pair_step P Q hp hQ hm (mirror_data _ _ he).2.2 ha.symm
    omega
termination_by P.natDegree
decreasing_by exact hlt

end OrderWindow
