module

public import Variations.Split

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open ReverseBounds

variable {K : Type} [Field K] [CharZero K] {b n k N M L r t i : ℕ}
  {P : Route K} {A B C : Finset ℕ}

namespace Route

def Ready (P : Route K) (n N M : ℕ) (A : Finset ℕ) :=
  ∀ i ∈ A, P.Good N n i ∧ Rich N M (P.old i)

structure Batch (P : Route K) (n N M L r : ℕ) (A : Finset ℕ) : Prop where
  card : A.card = 6*N
  good : ∀ i ∈ A, P.Good N n i
  height : ∀ i ∈ A, M+2*r < P.a i
  raised : ∀ i ∈ A, P.a i < P.z i
  cap : ∀ i ∈ A, (P.product i).natDegree ≤ L

lemma Ready.mono (h : P.Ready n N M A) (sub : B ⊆ A) : P.Ready n N M B :=
  fun i hi => h i (sub hi)

lemma Ready.double (h : P.Ready n N M A) (p : P.Valid b n) (pos : 0 < M)
    (size : N ≤ A.card) :
    ∃ B ⊆ A, B.card + N = A.card ∧ P.Ready n N (2*M) B := by
  obtain ⟨C,B,part,early⟩ := take_block size
  refine ⟨B,part.right,part.rest,?_⟩
  intro i hi
  have good := (h i (part.right hi)).1
  refine ⟨good,p.new_rich good.1.le part.size.ge (fun j hj => early j hj i hi) ?_⟩
  intro j hj
  obtain ⟨g,rich⟩ := h _ (part.left hj)
  obtain ⟨le,ge⟩ := p.growth g rich pos
  omega

theorem Ready.amplify (h : P.Ready n N M A) (p : P.Valid b n) (pos : 0 < M)
    (size : t*N ≤ A.card) :
    ∃ B ⊆ A, B.card + t*N = A.card ∧ P.Ready n N (2^t*M) B := by
  induction t generalizing A M with
  | zero => exact ⟨A,le_rfl,by simp,by simpa⟩
  | succ t ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨B,hb,count,larger⟩ := h.double p pos (by omega)
    obtain ⟨C,hc,count',grown⟩ := ih larger (by omega) (by omega)
    rw [pow_succ,mul_assoc,Nat.succ_mul]
    exact ⟨C,hc.trans hb,by omega,grown⟩

/-- Retain 6N products from the first 7N cheap positions. The N omitted
pivots are all at least the largest retained pivot, so two more blocks
suffice to separate the next batch. -/
theorem Ready.extract (h : P.Ready n N L A) (p : P.Valid b n) (pos : 0 < N)
    (gap : M+2*r < L) (size : 9*N ≤ A.card) :
    ∃ (B C : Finset ℕ) (M' L' : ℕ), B ⊆ A ∧ C ⊆ A ∧ Before B C ∧
      C.card + 9*N = A.card ∧ P.Batch n N M M' r B ∧
      M ≤ M' ∧ M'+2*r < L' ∧ P.Ready n N L' C := by
  obtain ⟨Y,Z,h₁,earlier⟩ := take_block (A := A) (k := 7*N) (by omega)
  have hy := h₁.size
  obtain ⟨B,H,h₂,horder⟩ := choose_small P.z (A := Y) (k := 6*N) (by omega)
  have bn := h₂.size
  have hn : N = H.card := by have := h₂.rest;omega
  obtain ⟨u,uh,highest⟩ := Finset.exists_max_image B P.z (Finset.card_pos.mp (by omega))
  let q := P.z u
  have sub : B ⊆ A := h₂.left.trans h₁.left
  have bounds (i : ℕ) (hi : i ∈ B) : L ≤ P.a i ∧ P.a i+L ≤ P.z i := by
    obtain ⟨good,rich⟩ := h i (sub hi)
    exact p.growth good rich (by omega)
  have big : 2*L ≤ q := by have := bounds u uh;unfold q;omega
  have more : P.Ready n N q Z := by
    intro i hi
    have good := (h i (h₁.right hi)).1
    refine ⟨good,p.new_rich good.1.le hn.le (fun j hj => earlier j (h₂.right hj) i hi)
      (fun j hj => horder u uh j hj)⟩
  have nz := h₁.rest
  obtain ⟨D,hd,dc,rich⟩ := more.double p (by omega) (by omega)
  obtain ⟨C,hc,cc,ready⟩ := rich.double p (by omega) (by omega)
  refine ⟨B,C,2*q,2*(2*q),sub,(hc.trans hd).trans h₁.right,
    earlier.mono h₂.left (hc.trans hd),by omega,⟨bn,fun i hi => (h i (sub hi)).1,?_,?_,?_⟩,
    by omega,by omega,ready⟩
  · intro i hi
    exact gap.trans_le (bounds i hi).1
  · intro i hi
    have := bounds i hi
    omega
  intro i hi
  have := (p.top (h i (sub hi)).1.1).2
  have := bounds i hi
  have hiq : P.z i ≤ q := highest i hi
  omega

end Route

end
end MultiplicationBudget.Variations
