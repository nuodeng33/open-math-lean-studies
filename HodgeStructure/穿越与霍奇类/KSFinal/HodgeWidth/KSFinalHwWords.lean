import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Convex.Hull

namespace KSFinal
namespace HodgeWidth

abbrev Vec (ι : Type*) := ι → ℤ
abbrev RatVec (ι : Type*) := ι → ℚ

variable {ι : Type*} {S : Set (Vec ι)}

def Signs (S : Set (Vec ι)) : Prop := ∀ s ∈ S, ∀ i, s i = 1 ∨ s i = -1
def Paired (S : Set (Vec ι)) : Prop := ∀ s ∈ S, -s ∈ S

inductive Word (S : Set (Vec ι)) : ℕ → Vec ι → Prop
  | nil : Word S 0 0
  | step {n : ℕ} {x s : Vec ι} (hs : s ∈ S) (h : Word S n x) :
      Word S (n+1) (s+x)

def Reach (S : Set (Vec ι)) (x : Vec ι) : Prop := ∃ n, Word S n x

def Fits (n : ℕ) (x : Vec ι) : Prop :=
  ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n ∧ x i % 2 = (n : ℤ) % 2

def Exact (S : Set (Vec ι)) : Prop :=
  ∀ (n : ℕ) (x : Vec ι), Reach S x → Fits n x → Word S n x

theorem single {s : Vec ι} (h : s ∈ S) : Word S 1 s := by
  simpa using Word.step h Word.nil

theorem Word.plus {m n : ℕ} {x y : Vec ι} (h : Word S m x) (k : Word S n y) :
    Word S (m+n) (x+y) := by
  induction h with
  | nil => simpa using k
  | step hs _ ih => simpa [add_assoc,Nat.succ_add] using Word.step hs ih

theorem Word.opposite {n : ℕ} {x : Vec ι} (h : Word S n x) (p : Paired S) :
    Word S n (-x) := by
  induction h with
  | nil => simpa using (Word.nil (S := S))
  | step hs _ ih => simpa [add_comm] using Word.step (p _ hs) ih

theorem Word.repeat {n : ℕ} {x : Vec ι} (h : Word S n x) (k : ℕ) :
    Word S (k*n) (k • x) := by
  induction k with
  | zero => simpa using (Word.nil (S := S))
  | succ k ih => rw [Nat.succ_mul,succ_nsmul]; exact ih.plus h

theorem Reach.plus {x y : Vec ι} (h : Reach S x) (k : Reach S y) :
    Reach S (x+y) := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,q⟩ := k
  exact ⟨_,p.plus q⟩

theorem Reach.times {x : Vec ι} (h : Reach S x) (k : ℕ) : Reach S (k • x) := by
  obtain ⟨_,p⟩ := h
  exact ⟨_,p.repeat k⟩

theorem Reach.neg {x : Vec ι} (h : Reach S x) (p : Paired S) : Reach S (-x) := by
  obtain ⟨_,q⟩ := h
  exact ⟨_,q.opposite p⟩

theorem Reach.intTimes {x : Vec ι} (h : Reach S x) (p : Paired S) (k : ℤ) :
    Reach S (k • x) := by
  cases k with
  | ofNat n => simpa using h.times n
  | negSucc n =>
    change Reach S ((-((n+1:ℕ) : ℤ)) • x)
    rw [neg_smul, natCast_zsmul]
    exact (h.times (n+1)).neg p

theorem Word.fits {n : ℕ} {x : Vec ι} (h : Word S n x) (p : Signs S) : Fits n x := by
  intro i
  induction h with
  | nil => simp
  | step hs _ ih =>
    rw [Pi.add_apply]
    have := p _ hs i
    omega

end HodgeWidth
end KSFinal
