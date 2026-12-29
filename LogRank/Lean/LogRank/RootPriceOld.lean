module

public import LogRank.RootPriceOrder

/-! For a fixed trial vector the second moment is a test against a single diagonal tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] [Fintype Y]
  {a : I → ℝ} {b : Matrix Y I ℝ} {P : Matrix I U ℝ}
variable [Fintype X] {R : X → Matrix I U ℝ} {v : X → Matrix Y I ℝ}
variable [Fintype V] {Q : X → Matrix I V ℝ}

def diagProbe (a : I → ℝ) (Q : Matrix I V ℝ) (u v : V) :=
    ∑ i, a i * Q i u * Q i v

theorem exact_probe (a : I → ℝ) (Q : Matrix I V ℝ) :
    (∑ v, ∑ u, (diagProbe a Q u v)^2) = second a Q := by
  rw [← show mixed a Q Q = second a Q by simp only [mixed,second,pow_two],mixed_sum]
  apply sum_congr rfl
  intro v _
  dsimp only [dotProduct,frame,diagProbe]
  simp only [pow_two]
  apply sum_congr rfl
  intro u _
  have hh : (∑ i, a i * Q i u * Q i v) = ∑ i, a i * Q i v * Q i u :=
    sum_congr rfl fun i _ => by ring
  rw [hh]

/-- All row-wise contractions use a single test on the original family. -/
theorem transfer (h : Aligned a b) (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (hs : t * ∑ i, a i ≤ budget a ∨
      t * mean (fun x => first a (R x)) ≤ budget a) (hc : 0 ≤ c)
    (hm : ∀ i, mean (fun x => Q x i ⬝ᵥ Q x i) ≤ 1)
    (hp : mean (fun x => ∑ v, ∑ u, (diagProbe a (Q x) u v)^2) ≤ c * budget a)
    (hw : ∀ x, Weaker (R x) (Q x)) (hsoft : soft a R t b v ≤ ε * budget a) :
    (total a R)^2 ≤ ε * (1+c) * (budget a)^2 := by
  apply recovery h ha ht hs _ _ hsoft hc
  · exact fun i => (PairLaw.mono fun x => (hw x).entry i).trans (hm i)
  · simp_rw [exact_probe] at hp
    exact (PairLaw.mono fun x => (hw x).second_le a).trans hp

end LogRank.RootPrice
