module

public import Variations.Lift

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K : Type} [Field K] [CharZero K] {A B : Finset ℕ} {x : ℕ → K[X]}
  {n k d M r b N i : ℕ} {W X : Space K} {Γ : ℕ → Finset K} {P : Route K}

def Limited (r N : ℕ) (V : Space K) : Prop :=
  ∀ j, Long r V j → j ≤ N

def Robust (r N : ℕ) (X : Space K) (n : ℕ) : Prop :=
  ∀ W ≤ X, finrank K X ≤ finrank K W + 4*N → Long r W n

namespace Route

lemma Selected.positive (s : P.Selected X W n k N M r A x Γ)
    (h : P.Valid b n) (pn : 0 < N) (sel : Anchors r (M+r) x A B) : 0 < B.card := by
  by_contra! bad
  have nonempty := Finset.card_pos.mp (show 0 < A.card from
    (show 0 < 4*N by positivity).trans_le s.size)
  obtain ⟨i,hi⟩ := nonempty
  have empty : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
  subst B
  obtain ⟨q,nq,hq,he⟩ := sel.rejection i hi (by simp)
  have hz := (s.height i hi).trans ((s.raised i hi).trans_le
    ((s.rows i hi).height h (s.good i hi).1))
  have nx : x i ≠ 0 := by intro e;rw [e,natDegree_zero] at hz;omega
  rw [show prior ∅ i = ∅ by simp [prior],collect_empty,Submodule.bot_mul,bot_sup_eq] at he
  have lt := mem_low.mp he
  rw [natDegree_mul nx nq] at lt
  omega

lemma Selected.upper (s : P.Selected X W n k N M r A x Γ) (hw : W ≤ P.V k)
    (lim : Limited r N (P.V k)) (sel : Anchors r (M+r) x A B) : B.card ≤ N := by
  have he := lift_to (zero_long r (W ⊓ X)) s.start (fun i hi => (s.rows i hi).lift) sel
  rw [Nat.zero_add] at he
  exact lim _ (he.mono hw)

lemma Selected.afford (s : P.Selected X W n k N M r A x Γ) (h : P.Valid b n)
    (pn : 0 < N) (sel : Anchors r (M+r) x A B) (le : B.card ≤ N) :
    ∃ i ∈ A, i ∉ B ∧ ∃ S : Directions K, P.loss S i ≤ 4*N ∧
      (∀ d ∈ S, ∀ j ∈ B, ∀ a ∈ Γ j, d a = 0) ∧
      (∀ d ∈ S, ∀ a ∈ Γ i, d a = 0) := by
  classical
  let F := B.biUnion Γ
  have fc : F.card ≤ 2*N*N := by
    calc
      F.card ≤ ∑ i ∈ B, (Γ i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ B, (2*N) := Finset.sum_le_sum fun j hj => (s.rows j (sel.sub hj)).card
      _ = 2*N*B.card := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
      _ ≤ 2*N*N := Nat.mul_le_mul_left _ le
  let T := restrict ⊤ F
  have cost := h.restrict_total top_finite F
  have count : 3*N ≤ (A \ B).card := by
    rw [Finset.card_sdiff_of_subset sel.sub]
    have := s.size
    omega
  have chosen : ∃ i ∈ A \ B, P.penalty T ⊤ i ≤ N := by
    by_contra! all
    have sub : A \ B ⊆ Finset.range n :=
      fun j hj => Finset.mem_range.mpr (s.good j (Finset.mem_sdiff.mp hj).1).1
    have big : 3*N*N ≤ ∑ i ∈ Finset.range n, P.penalty T ⊤ i := by
      calc
        _ ≤ (A \ B).card*N := Nat.mul_le_mul_right _ count
        _ = ∑ _i ∈ A \ B, N := by rw [Finset.sum_const,smul_eq_mul]
        _ ≤ ∑ i ∈ A \ B, P.penalty T ⊤ i := Finset.sum_le_sum fun j hj => (all j hj).le
        _ ≤ _ := Finset.sum_le_sum_of_subset sub
    have small : 3*N*N ≤ 2*N*N := big.trans (cost.trans fc)
    nlinarith
  obtain ⟨i,hi,cheap⟩ := chosen
  obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hi
  refine ⟨i,mem,no,restrict T (Γ i),?_,?_,?_⟩
  · have h₁ := (s.good i mem).2
    have h₂ := h.restrict_single (restrict_finite top_finite F).1 (Γ i) (s.good i mem).1
    have h₃ := (s.rows i mem).card
    unfold penalty at cheap
    unfold T at cheap ⊢
    omega
  · intro d hd j hj a ha
    exact (restrict_mem.mp (restrict_mem.mp hd).1).2 _ (Finset.mem_biUnion.mpr ⟨j,hj,ha⟩)
  exact fun _ hd => (restrict_mem.mp hd).2

end Route

end
end MultiplicationBudget.Variations
