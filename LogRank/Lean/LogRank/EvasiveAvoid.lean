module

public import LogRank.EvasiveOne

/-! No fully expensive restriction of a given size. This condition passes to actual submatrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Sparse

def Avoid (f : X → Y → Bool) (n : ℕ) :=
  ∀ (a : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
    detCommComplexity (fun i j => f (a i) (e j)) ≤ n

variable {f : X → Y → Bool}

theorem Avoid.restrict (h : Avoid f n) (a : I ↪ X) (e : J ↪ Y) :
    Avoid (fun i j => f (a i) (e j)) n :=
  fun i j => h (i.trans a) (j.trans e)

theorem Avoid.swap (h : Avoid f n) : Avoid (Function.swap f) n :=
  fun i j => ((computes_iff _).mpr (h j i)).swap.cost_le

theorem Avoid.strip (h : Avoid f n) (A : Finset X) : Avoid (LogRank.strip f A) n :=
  h.restrict (Function.Embedding.subtype _) (Function.Embedding.refl _)

theorem Avoid.reduce (h : Avoid f n) : Avoid (reduced f) n :=
  h.restrict ⟨representative f,representative_injective f⟩
    ⟨representative (Function.swap f),representative_injective _⟩

theorem Avoid.strips [Fintype X] [Fintype Y] (h : Avoid f n)
    (hr : (bitMatrix f).rank ≤ r) (hh : 2 ≤ r) (hm : r ≤ 2^n) :
    Direction f (retain 8 r) (2^fee 8 n) := by
  by_cases ht : 2 ≤ (bitMatrix f).rank
  · suffices hh' : Direction f (retain 8 (bitMatrix f).rank) (2^fee 8 n) from
      hh'.mono (retain_mono hr) le_rfl
    by_contra hn
    obtain ⟨a,e,_,he⟩ := force (f := f) (r := (bitMatrix f).rank) rfl ht (hr.trans hm) hn
    exact Nat.not_succ_le_self _ (he.symm.trans_le (h a e))
  exact cheap hh (Nat.two_pow_pos _) (by rw [matrix_eq];omega)

def Below (n r d : ℕ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Avoid f n → (bitMatrix f).rank ≤ r → Computes f d

end LogRank.Evasive
