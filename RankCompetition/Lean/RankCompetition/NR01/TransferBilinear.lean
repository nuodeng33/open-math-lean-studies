module

public import RankCompetition.NR01.TransferCoupling
public import RankCompetition.NR01.TransferDisjointSupport

/-! A low-rank, hollow, positive-off-diagonal matrix represented
as a bilinear form with a nonnegative symmetric middle matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Coupling
open SpanCuts

variable {I V : Type*} [Fintype I]
  (Q : Coupling I) (F : V → I → ℝ)

def gram : Matrix V V ℝ := Matrix.of F * Q.q * (Matrix.of F)ᵀ

lemma gram_eq (x y) :
    Q.gram F x y = ∑ i, ∑ j, F x i * Q.q i j * F y j := by
  rw [gram,Matrix.mul_apply,sum_comm (f := fun i j => F x i * Q.q i j * F y j)]
  exact sum_congr rfl fun j _ => by rw [Matrix.mul_apply,sum_mul];rfl

structure Model : Prop where
  nonneg : ∀ x i, 0 ≤ F x i
  zero : ∀ x, Q.gram F x x = 0
  positive : ∀ x y, x ≠ y → 0 < Q.gram F x y
  low : (Q.gram F).rank ≤ 3

variable {Q F}

lemma Model.exclusive (h : Q.Model F) (x i j) (hi : F x i ≠ 0) (hj : F x j ≠ 0) :
    Q.q i j = 0 := by
  have he := h.zero x
  rw [gram_eq] at he
  have hn (k l) : 0 ≤ F x k * Q.q k l * F x l :=
    mul_nonneg (mul_nonneg (h.nonneg _ _) (Q.nn _ _)) (h.nonneg _ _)
  have h₁ := (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg (s := univ)
    (fun l _ => hn k l))).mp he i (mem_univ _)
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun l _ => hn i l)).mp h₁ j (mem_univ _)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hj)).resolve_left hi

lemma Model.independent (h : Q.Model F) (x) : Q.graph.Independent (mark F x) := by
  intro i hi j hj he
  exact (mem_filter.mp he).2.resolve_right (fun ht => ht
    (h.exclusive x i j (mem_filter.mp hi).2 (mem_filter.mp hj).2))

lemma Model.witness (h : Q.Model F) (x y) (hne : x ≠ y) :
    ∃ i j, F x i ≠ 0 ∧ F y j ≠ 0 ∧ Q.q i j ≠ 0 := by
  by_contra! hh
  have he := h.positive x y hne
  rw [gram_eq] at he
  apply he.ne'
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : F x i = 0
  · simp [hi]
  by_cases hj : F y j = 0
  · simp [hj]
  rw [hh i j hi hj,mul_zero,zero_mul]

variable [Fintype V]

lemma Model.distinguishes (h : Q.Model F) : distinguishes F := by
  intro x y hne
  obtain ⟨i,j,hi,hj,hq⟩ := h.witness x y hne
  refine ⟨i,j,hi,hj,?_⟩
  intro z _
  by_contra! h'
  exact hq (h.exclusive z i j h'.1 h'.2)

lemma Model.dim_le (h : Q.Model F) (hq : Q.q.rank = Fintype.card I) :
    2 * dim F univ ≤ Fintype.card I + 3 := by
  have he : dim F univ = (Matrix.of F)ᵀ.rank := by
    rw [← Matrix.finrank_span_range_col]
    have hr : F '' (↑(univ : Finset V) : Set V) = Set.range F := by ext; simp
    rw [dim,hull,hr]
    rfl
  have hu := Matrix.rank_mul_ge (Matrix.of F) Q.q
  have hv := Matrix.rank_mul_ge (Matrix.of F * Q.q) (Matrix.of F)ᵀ
  have hw := h.low
  unfold gram at hw
  rw [he,Matrix.rank_transpose]
  rw [Matrix.rank_transpose] at hv
  omega

lemma Model.full_bound (h : Q.Model F) (hq : Q.q.rank = Fintype.card I) :
    8 * Fintype.card V ^ 2 ≤ (8 + Fintype.card I % 2) * 2^(Fintype.card I) := by
  by_cases hc : Fintype.card V ≤ 1
  · have hl : Fintype.card V ^ 2 ≤ 1 := by simpa using Nat.pow_le_pow_left hc 2
    have hu : 1 ≤ 2 ^ Fintype.card I := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le (Fintype.card I))
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (hl.trans hu)
  apply h.distinguishes.bound _ (h.dim_le hq)
  intro x he
  have hu : 1 < (univ : Finset V).card := by rw [card_univ];omega
  obtain ⟨a,_,b,_,hab⟩ := one_lt_card.mp hu
  obtain ⟨y,hy⟩ : ∃ y, x ≠ y := by
    by_cases hx : x = a
    · exact ⟨b,hx.symm ▸ hab⟩
    exact ⟨a,hx⟩
  obtain ⟨i,_,hi,_,_⟩ := h.witness x y hy
  exact hi (congrFun he i)

end RankCompetition.NR01.Transfer.Coupling
