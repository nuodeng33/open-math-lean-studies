import RankCompetition.TR05.ConfluentTest
import RankCompetition.TR05.Certified

/-!
Full admissible rank range for large ambient dimension, including odd
top rank. The integer p is the affine tangent dimension of one summand.
The sufficient bound is N ≥ 4p(p − 1)².
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

/-- A coupled rank criterion for divergence. -/
theorem paired (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (hs : let h := ∑ i, (n i - 1)
          ((r+1)/2 - 1 + h)*(2*h+1) < ∏ i, n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  obtain ⟨_,_,_,hne,ht,hw⟩ := Pair.Block.confluent_test p hd hn hr hg (by
    rw [Growth.Height,card_coord,card_cell];exact hs)
  exact ⟨Pair.infinite_of_test hd hn hr hg hne ht hw,Pair.angular hd hn hr hg⟩

theorem paired_budget {h N : ℕ} (hr : 2 ≤ r)
    (hN : 4*h^2*(1+h) ≤ N) (ha : r*(1+h) ≤ N) :
    ((r+1)/2 - 1 + h)*(2*h+1) < N := by
  let A := max (4*h^2) r
  have h₁ : A*(1+h) ≤ N := by
    unfold A
    rcases le_total (4*h^2) r with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have h₂ : 2*((r+1)/2 - 1 + h) + 1 ≤ A + 2*h := by
    have : r ≤ A := le_max_right _ _
    omega
  have h₃ : 4*h^2 ≤ A := le_max_left _ _
  have h₄ := Nat.mul_le_mul_right (2*h+1) h₂
  rw [add_mul,one_mul,mul_assoc] at h₄
  nlinarith only [h₁,h₃,h₄]

theorem high_formats (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (hN : let h := ∑ i, (n i - 1)
          4*h^2*(1+h) ≤ ∏ i, n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  paired hd hn hr hg (paired_budget hr hN (ambient hd hn hr hg))

theorem high_binary_count (d : ℕ) (hd : 14 ≤ d) :
    4*d^2*(1+d) ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨x,he⟩ : ∃ x : ℕ, d = x+14 := ⟨d-14,by omega⟩
    rw [he]
    ring_nf
    omega

/-- In particular no parity or extra smaller-format hypothesis is
needed for any binary format of order at least fourteen. -/
theorem high_binary (hd : 14 ≤ d) (hn : ∀ i, n i = 2) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  apply high_formats (by omega) (fun i => (hn i).ge) hr hg
  simpa [hn] using high_binary_count d hd

end RankCompetition.TR05
