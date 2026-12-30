module

public import LogRank.LatchExtend

/-! The selector can have different certificates on every full input.
In particular, later queries in a binary tree may depend on earlier answers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oracle

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals
variable {X Y I J : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {P : (Fin r → Bool) → I} {C : I → Y → Bool}
variable {g : Y → Bool} {D : Finset (Finset Y)}

def Short (P : (Fin r → Bool) → I) (k : ℕ) :=
  ∀ b, ∃ S : Finset (Fin r), S.card ≤ k ∧
    ∀ c, (∀ i ∈ S, c i = b i) → P c = P b

inductive Queries (r : ℕ) (I : Type) : Type
  | leaf : I → Queries r I
  | ask : Fin r → Queries r I → Queries r I → Queries r I

def Queries.read : Queries r I → (Fin r → Bool) → I
  | .leaf i, _ => i
  | .ask j A B, b => if b j then B.read b else A.read b

def Queries.cost : Queries r I → ℕ
  | .leaf _ => 0
  | .ask _ A B => max A.cost B.cost + 1

theorem Queries.short (T : Queries r I) (h : T.cost ≤ k) : Short T.read k := by
  intro b
  induction T generalizing k with
  | leaf i => exact ⟨∅,by simp,fun _ _ => rfl⟩
  | ask j A B ha hb =>
    rw [cost] at h
    cases he : b j with
    | false =>
      obtain ⟨S,hS,hp⟩ := ha (k:=A.cost) le_rfl
      refine ⟨insert j S,(card_insert_le ..).trans (by omega),fun c hc => ?_⟩
      have hx := hc j (mem_insert_self ..)
      simp only [read,hx,he,Bool.false_eq_true,ite_false]
      exact hp c (fun i hi => hc i (mem_insert_of_mem hi))
    | true =>
      obtain ⟨S,hS,hp⟩ := hb (k:=B.cost) le_rfl
      refine ⟨insert j S,(card_insert_le ..).trans (by omega),fun c hc => ?_⟩
      have hx := hc j (mem_insert_self ..)
      simp only [read,hx,he,ite_true]
      exact hp c (fun i hi => hc i (mem_insert_of_mem hi))

def replace (b : Fin r → Bool) (i : Fin r) (z : Bool) : Fin r → Bool :=
  fun j => if j=i then z else b j

theorem pair (hp : Short P k) (i : Fin r) (b : Fin r → Bool) :
    ∃ S : Finset (Fin r), S.card ≤ 2*k ∧ i ∉ S ∧
      ∀ c, (∀ j ∈ S, c j = b j) → P c = P (replace b i (c i)) := by
  obtain ⟨A,ha,he⟩ := hp (replace b i false)
  obtain ⟨B,hb,hf⟩ := hp (replace b i true)
  refine ⟨(A ∪ B).erase i, (card_erase_le ..).trans ((card_union_le ..).trans (by omega)),
    by simp,fun c hc => ?_⟩
  cases hz : c i
  · apply he
    intro j hj
    by_cases h : j = i
    · subst j; simp [replace,hz]
    simpa [replace,h] using hc j (mem_erase.mpr ⟨h,mem_union_left _ hj⟩)
  apply hf
  intro j hj
  by_cases h : j = i
  · subst j; simp [replace,hz]
  simpa [replace,h] using hc j (mem_erase.mpr ⟨h,mem_union_right _ hj⟩)

end LogRank.Oracle
