module

public import LogRank.ErasureMain

/-! A true sign table of low VC dimension can respond to each test separately. Set membership on erased entries is irrelevant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {S : Finset X} {T : Finset Y}

/-- Remove some coordinates and labels, then erase individual entries.
The tests range only over unerased cubes. -/
def Answer (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (s c : ℕ) :=
  ∃ A ⊆ S, ∃ B ⊆ T, ∃ q b d : ℕ,
    S.card ≤ 2^q*A.card ∧ T.card ≤ 2^q*B.card ∧ q+1 ≤ c ∧ q+(4*b+height s*(128*d)) ≤ c ∧
    ∃ E : Matrix ↥A ↥B ℝ, s*nnz E ≤ b*(A.card*B.card) ∧
      Respond (block f A B) E d (2/3)

omit [Fintype X] [Fintype Y] in
theorem Answer.offer (h : Answer f S T s c) : Offer f S T s c := by
  obtain ⟨A,ha,B,hb,q,b,d,hx,hy,h₁,h₂,E,he,hg⟩ := h
  exact ⟨A,ha,B,hb,q,q,b,_,hx,hy,h₁,h₂,E,he,Small.few (Respond.small hg) s⟩

omit [Fintype X] [Fintype Y] in
theorem exact_answer {b : Bool} (h : ∀ i j, f i j = b) : Respond f 0 0 (2/3) := by
  intro n C
  have ht : Small f 0 0 := by
    intro k K
    by_contra! hk
    have h₁ := (K.reads ⟨0,hk⟩ (fun _ => false)).symm.trans (h _ _)
    have h₂ := (K.reads ⟨0,hk⟩ (fun _ => true)).symm.trans (h _ _)
    exact Bool.false_ne_true (h₁.trans h₂.symm)
  refine ⟨f,ht,?_⟩
  simp only [gain,score,C.reads,hit,↓reduceIte,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

omit [Fintype X] [Fintype Y] in
theorem answer_of_covers (h₀ : Covers f false (2^t)) (h₁ : Covers f true (2^t))
    (hc : t+2 ≤ c) (s : ℕ) (S : Finset X) (T : Finset Y) :
    Answer f S T s c := by
  obtain ⟨A,ha,B,hb,hx,hy,b,he⟩ := large_block_of_covers (Nat.two_pow_pos _) h₀ h₁ S T
  rw [← mul_two,← pow_succ] at hx hy
  exact ⟨A,ha,B,hb,t+1,0,0,hx,hy,hc,by simp;omega,0,by simp [nnz],
    exact_answer (f := block f A B) (b := b) fun i j => he i i.property j j.property⟩

end LogRank.Erasure
