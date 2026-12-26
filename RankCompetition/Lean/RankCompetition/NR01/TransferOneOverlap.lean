module

public import RankCompetition.NR01.TransferSingleFiber

/-! Two parts need only agree modulo one extra direction outside
the polygon column space. Separate the coefficient signs and
normalize each nonzero coefficient before using the word bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon

variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} [NeZero n]
  {A : Map n I} {B : Map n J} {f : Fin n → ℝ} {W : Finset (Fin n)}

def Shifted (A : Map n I) (B : Map n J) (f : Fin n → ℝ) (W : Finset (Fin n)) :=
  ∀ i ∈ W, ∃ (x : I → ℝ) (y : J → ℝ) (s : ℝ), (∀ k, 0 ≤ x k) ∧
    (∀ k, 0 ≤ y k) ∧ A x + B y = column i.rev ∧ A x - s • f ∈ hull n

omit [Fintype I] [NeZero n] in
lemma normalize (ha : Positive A)
    {x : I → ℝ} (hx : ∀ k, 0 ≤ x k) {y : Fin n → ℝ} (hy : ∀ j, 0 ≤ y j)
    {i : Fin n} (he : A x + y = column i.rev) {s : ℝ} (hs : 0 < s)
    (hf : A x - s • f ∈ hull n) :
    ∃ z, (∀ k, 0 ≤ z k) ∧ A z - f ∈ hull n ∧
      ∀ j, column i.rev j = 0 → A z j = 0 := by
  refine ⟨s⁻¹ • x,fun k => mul_nonneg (inv_pos.mpr hs).le (hx k),?_,?_⟩
  · have hu := (hull n).smul_mem s⁻¹ hf
    rw [smul_sub,inv_smul_smul₀ hs.ne'] at hu
    rw [map_smul]
    exact hu
  intro j hj
  have hz := ((add_eq_zero_iff_of_nonneg (ha x hx j) (hy j)).mp ((congrFun he j).trans hj)).1
  rw [map_smul,Pi.smul_apply,smul_eq_mul,hz,mul_zero]

lemma shifted_bound (ha : Positive A) (hb : Positive B) (hn : 3 ≤ n)
    (hf : f ∉ hull n) (hs : Shifted A B f W) :
    (W.card : ℝ) ≤ 5 * (goldenRatio^(Fintype.card I) + goldenRatio^(Fintype.card J)) := by
  unfold Shifted at hs
  choose! x y s hx hy he hh using hs
  have hm (i) (hi : i ∈ W) : B (y i) - s i • (-f) ∈ hull n := by
    have ht := (hull n).sub_mem (column_mem i.rev) (hh i hi)
    rw [← he i hi] at ht
    rw [show A (x i)+B (y i)-(A (x i)-s i • f) = B (y i)-s i • (-f) by
      rw [smul_neg];abel] at ht
    exact ht
  have he' (i) (hi : i ∈ W) : B (y i) + A (x i) = column i.rev :=
    (add_comm _ _).trans (he i hi)
  let P := W.filter fun i => 0 < s i
  let N := W.filter fun i => s i < 0
  let U := W.filter fun i => s i = 0 ∧ A (x i) ≠ 0
  let V := W.filter fun i => s i = 0 ∧ A (x i) = 0
  have hp : (P.card : ℝ) ≤ 2*goldenRatio^(Fintype.card I) +
      2*goldenRatio^(Fintype.card J) := by
    apply pair_count hn hf ha hb
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      exact normalize ha (hx i hi) (hb _ (hy i hi)) (he i hi) hp (hh i hi)
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact normalize hb (hy i hi) (ha _ (hx i hi)) (he' i hi) hp (hm i hi)
  have hq : (N.card : ℝ) ≤ 2*goldenRatio^(Fintype.card I) +
      2*goldenRatio^(Fintype.card J) := by
    apply pair_count hn (f := -f) (fun h => hf ((hull n).neg_mem_iff.mp h)) ha hb
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      refine normalize ha (hx i hi) (hb _ (hy i hi)) (he i hi) (neg_pos.mpr hp) ?_
      simpa using hh i hi
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    refine normalize hb (hy i hi) (ha _ (hx i hi)) (he' i hi) (neg_pos.mpr hp) ?_
    simpa using hm i hi
  have hu : (U.card : ℝ) ≤ goldenRatio^(Fintype.card I) := by
    apply single_count hn ha
    intro i hi
    obtain ⟨hi,h₀,h₁⟩ := mem_filter.mp hi
    exact unshift hn ha (hx i hi) (hb _ (hy i hi)) (he i hi) (by simpa [h₀] using hh i hi) h₁
  have hv : (V.card : ℝ) ≤ goldenRatio^(Fintype.card J) := by
    apply single_count hn hb
    intro i hi
    obtain ⟨hi,_,h₁⟩ := mem_filter.mp hi
    exact ⟨y i,hy i hi,by simpa [h₁] using he i hi⟩
  have hsub : W ⊆ (P ∪ N) ∪ (U ∪ V) := by
    intro i hi
    simp only [P,N,U,V,mem_union,mem_filter]
    rcases lt_trichotomy (s i) 0 with h|h|h
    · exact .inl (.inr ⟨hi,h⟩)
    · by_cases ha' : A (x i) = 0
      · exact .inr (.inr ⟨hi,h,ha'⟩)
      exact .inr (.inl ⟨hi,h,ha'⟩)
    exact .inl (.inl ⟨hi,h⟩)
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have ht : (W.card : ℝ) ≤ (P.card + (N.card : ℝ)) + (U.card + (V.card : ℝ)) := by
    exact_mod_cast hc
  linarith

end RankCompetition.NR01.Transfer.Fibers
