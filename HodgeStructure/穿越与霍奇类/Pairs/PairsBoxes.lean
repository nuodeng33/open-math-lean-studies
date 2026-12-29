import PairsFit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

noncomputable section
namespace RootBudget
variable {K : Type} [Field K] {s : Polynomial K} {n m k r : ℕ}
variable {ι : Type} [Fintype ι]
open Polynomial Finset

abbrev Word (ι : Type) := ι → Bool

structure Scheme (K ι : Type) [Field K] [Fintype ι] (m k : ℕ) where
  fees : ι → ℕ
  part : ι → ℕ → K[X]
  total : ∑ i, fees i ≤ Fintype.card ι * m + k

def handles (n : ℕ) (s : K[X]) (p : Scheme K ι m k) (v : Word ι) :=
  ∀ i, Fit n s (p.fees i) (p.part i) (v i)

variable {B : Type} {S : B → Word ι → Prop}

def lowerData (n : ℕ) (s : K[X]) (m k : ℕ) (S : B → Word ι → Prop) : Prop :=
  ∀ b, ∃ p : Scheme K ι m k, ∀ v, S b v → handles n s p v

def upperData (n : ℕ) (s : K[X]) (m k : ℕ) (S : B → Word ι → Prop) : Prop :=
  ∀ p : Scheme K ι m k, ∃ b, ∀ v, handles n s p v → S b v

def box (n : ℕ) (s : K[X]) (m k : ℕ) (ι : Type) [Fintype ι] :
    Scheme K ι m k → Word ι → Prop := handles n s

theorem actual (n m k : ℕ) (s : K[X]) :
    lowerData n s m k (box n s m k ι) ∧ upperData n s m k (box n s m k ι) :=
  ⟨fun p => ⟨p,fun _ e => e⟩,fun p => ⟨p,fun _ e => e⟩⟩

def rich (p : Scheme K ι m k) := univ.filter fun i => m < p.fees i

theorem rich_bound {p : Scheme K ι m k} {v : Word ι}
    (hs : IsRootJet (2*m+1) s) (hw : handles (2*m+1) s p v) : (rich p).card ≤ k := by
  have hl : ∀ i, m + (if m < p.fees i then 1 else 0) ≤ p.fees i := by
    intro i
    have := fitCost hs (by omega) (hw i)
    split <;> omega
  have g := (sum_le_sum (s := univ) fun i _ => hl i).trans p.total
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,←sum_filter,sum_const,smul_eq_mul,
    mul_one] at g
  exact Nat.le_of_add_le_add_left g

theorem outsideAgree {p : Scheme K ι m k} {v w : Word ι}
    (hs : IsRootJet (2*m+1) s) (hm : 0 < m) (hv : handles (2*m+1) s p v)
    (hw : handles (2*m+1) s p w) (i : ι) (hi : i ∉ rich p) : v i = w i := by
  by_contra hn
  have hh := dualCost hs (by omega) (hv i) (hw i) hn
  exact hi (mem_filter.mpr ⟨mem_univ i,by omega⟩)


end RootBudget
