import CircuitKernel
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.BigOperators

/-! Coordinates for ordinary generators, a single lift and their residue tests. -/

namespace CircuitLabels
open Finset
noncomputable section

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V]

abbrev Coeff (I : Type*) := Row I → ℤ

def combine (f : Row I → V) (a : Coeff I) := ∑ m, a m • f m

def Ordinary (f : Row I → V) (x : V) : Prop :=
  ∃ a, Supported a ∧ combine f a = x

def Saturation (f : Row I → V) (x : V) : Prop :=
  ∃ d : ℕ, 0 < d ∧ Ordinary f ((d : ℤ) • x)

def Lift (f : Row I → V) (n : ℕ) (g : V) (r : I) (b : Coeff I) :=
  Supported b ∧ b (pair r r) = 1 ∧ combine f b = (n : ℤ) • g

def Good (f : Row I → V) (n : ℕ) :=
  ∀ p : ℕ, p.Prime → ¬p ∣ n → ∀ (a : Coeff I) (x : V),
    Supported a → combine f a = (p : ℤ) • x → ∀ m, (p : ℤ) ∣ a m

def Coupled (f : Row I → V) (n : ℕ) (g : V) :=
  ∀ p : ℕ, p.Prime → p ∣ n →
    ∃ extra : Finset I → (I → I → ZMod p) → ZMod p,
    ∀ (a : Coeff I) (z : ℤ) (x : V), Supported a →
      combine f a + z • g = (p : ℤ) • x →
      -(z : ZMod p) = 0 ∧
      ∀ S q, Centered S q →
        table (fun m => (a m : ZMod p)) S q + (z : ZMod p) * extra S q = 0

theorem linear (f : Row I → V) (a b : Coeff I) (u v : ℤ) :
    combine f (fun m => u*a m + v*b m) = u • combine f a + v • combine f b := by
  simp only [combine,add_smul,mul_smul,sum_add_distrib,smul_sum]

theorem multiple (f : Row I → V) (a : Coeff I) (u : ℤ) :
    combine f (fun m => u*a m) = u • combine f a := by
  simp only [combine,mul_smul,smul_sum]

omit [Fintype I] [LinearOrder I] in
theorem supported_linear {a b : Coeff I} (ha : Supported a) (hb : Supported b)
    (u v : ℤ) : Supported (fun m => u*a m + v*b m) := by
  intro m hn
  by_cases h : a m = 0
  · exact hb _ (fun h' => hn (by simp [h,h']))
  · exact ha _ h

omit [Fintype I] [LinearOrder I] in
theorem supported_mod {a : Coeff I} (ha : Supported a) (p : ℕ) :
    Supported (fun m => (a m : ZMod p)) := by
  intro m hn
  exact ha _ (fun h => hn (by simp [h]))

variable {f : Row I → V} {n : ℕ} {g x : V} {r : I} {b : Coeff I}

theorem normalize (hl : Lift f n g r b) (hx : Ordinary f x) :
    ∃ (a : Coeff I) (z : ℤ), Supported a ∧ a (pair r r) = 0 ∧
        combine f a + z • g = x := by
  obtain ⟨c,hc,h⟩ := hx
  let u := c (pair r r)
  refine ⟨fun m => 1*c m + (-u)*b m,u*n,supported_linear hc hl.1 _ _,?_,?_⟩
  · simp [hl.2.1,u]
  · rw [linear,hl.2.2,h,one_smul,neg_smul,mul_smul,add_assoc,neg_add_cancel,add_zero]

end
end CircuitLabels
