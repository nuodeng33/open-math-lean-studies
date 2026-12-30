import KSFinalCuUpward
import Mathlib.Algebra.BigOperators.Module

namespace KSFinal
namespace CarrierUnion

open Finset

variable {I : Type*} [DecidableEq I]

def one (i : I) : I → ℕ := fun k => if i = k then 1 else 0

/-- A use is a single source copy, optionally left unspent. -/
inductive Use (P : I → ℤ → Prop) : (I → ℕ) → ℤ → Prop where
  | nil : Use P 0 0
  | take {i : I} {z : ℤ} : P i z → Use P (one i) z
  | add {b c m n} : Use P b m → Use P c n → Use P (b+c) (m+n)
  | grow {b c m} : Use P b m → b ≤ c → Use P c m

namespace Use

variable {P : I → ℤ → Prop} {b : I → ℕ} {m : ℤ}

theorem times (h : Use P b m) (k : ℕ) : Use P (k • b) ((k:ℤ)*m) := by
  induction k with
  | zero => simpa using (nil (P := P))
  | succ k ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add h

theorem signed (p : Use P b m) (q : Use P b (-m)) (k : ℤ) :
    Use P (k.natAbs • b) (k*m) := by
  cases k with
  | ofNat n => exact p.times n
  | negSucc n =>
    change Use P ((n+1) • b) ((-((n+1:ℕ):ℤ))*m)
    rw [neg_mul,← mul_neg]
    exact q.times _

theorem sum {J : Type*} (s : Finset J) (b : J → I → ℕ) (m : J → ℤ)
    (h : ∀ j ∈ s, Use P (b j) (m j)) :
    Use P (∑ j ∈ s, b j) (∑ j ∈ s, m j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (nil (P := P))
  | @insert j s n ih =>
    rw [sum_insert n,sum_insert n]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

end Use

variable {J : Type*} {P : J → Type*}

def offers (color : ∀ j, P j → I) (d : ∀ j, P j → ℤ) (i : I) (z : ℤ) : Prop :=
  ∃ j s, color j s = i ∧ (z = d j s ∨ z = -d j s)

variable [Fintype J] [∀ j, Fintype (P j)]

theorem unroll (color : ∀ j, P j → I) (d z : ∀ j, P j → ℤ) :
    Use (offers color d) (cost color z) (value d z) := by
  have e : cost color z = ∑ j, ∑ s, (z j s).natAbs • one (color j s) := by
    funext i
    simp [cost,one]
  rw [e,value]
  apply Use.sum
  intro j _
  apply Use.sum
  intro s _
  exact Use.signed (.take ⟨j,s,rfl,.inl rfl⟩) (.take ⟨j,s,rfl,.inr rfl⟩) _

end CarrierUnion
end KSFinal
