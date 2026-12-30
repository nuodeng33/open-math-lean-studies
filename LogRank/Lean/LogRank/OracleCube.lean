module

public import LogRank.OracleDifference

/-! Constant edge differences of a Boolean function force a
literal whenever any one of them is nonzero. -/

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

def base (r : ℕ) : Fin r → Bool := fun _ => false

theorem unchanged {y : Y} (h : ∀ i b, edge P C i b y = 0) (w : Fin r → Bool) :
    C (P w) y = C (P (base r)) y := by
  let B := fun (S : Finset (Fin r)) (j : Fin r) => if j ∈ S then w j else false
  have hh (S) : C (P (B S)) y = C (P (base r)) y := by
    induction S using Finset.induction_on with
    | empty => simp [B]; rfl
    | @insert i S hi ih =>
      rw [← ih]
      have h₀ : replace (B S) i false = B S := by
        funext j
        by_cases he : j = i
        · subst j; simp [replace,B,hi]
        simp [replace,he]
      have h₁ : B (insert i S) = replace (B S) i (w i) := by
        funext j
        by_cases he : j = i
        · subst j; simp [replace,B]
        simp [replace,B,he]
      have he := h i (B S)
      rw [edge,h₀,sub_eq_zero] at he
      rw [h₁]
      cases w i
      · rw [h₀]
      exact bit_inj he
  simpa [B] using hh univ

theorem pin {i : Fin r} {y : Y} (w : Fin r → Bool) :
    (edge P C i w y = 1 → C (P w) y = w i) ∧
    (edge P C i w y = -1 → C (P w) y = !(w i)) := by
  have he : replace w i (w i) = w := by
    funext j
    by_cases h : j = i <;> simp [replace,h]
  cases hw : w i <;> rw [hw] at he
  · rw [edge,he]
    cases C (P w) y <;> cases C (P (replace w i true)) y <;> norm_num [bit]
  rw [edge,he]
  cases C (P w) y <;> cases C (P (replace w i false)) y <;> norm_num [bit]

theorem classify (hs : ∀ i b c, ∀ y z, Good D P C y → Good D P C z →
    edge P C i b y = edge P C i c z) :
    (∀ y, Good D P C y → ∀ b, C (P b) y = C (P (base r)) y) ∨
      ∃ i : Fin r, (∀ y, Good D P C y → ∀ b, C (P b) y = b i) ∨
        ∀ y, Good D P C y → ∀ b, C (P b) y = !(b i) := by
  by_cases h : ∀ y, Good D P C y → ∀ i b, edge P C i b y = 0
  · exact .inl fun y hy => unchanged (h y hy)
  push Not at h
  obtain ⟨y,hy,i,b,he⟩ := h
  have hv : edge P C i b y = 1 ∨ edge P C i b y = -1 := by
    unfold edge at he ⊢
    generalize C (P (replace b i true)) y = j at he ⊢
    generalize C (P (replace b i false)) y = z at he ⊢
    cases j <;> cases z <;> norm_num [bit] at *
  refine .inr ⟨i,?_⟩
  rcases hv with h' | h'
  · exact .inl fun z hz w => (pin w).1 ((hs i w b z y hz hy).trans h')
  exact .inr fun z hz w => (pin w).2 ((hs i w b z y hz hy).trans h')

end LogRank.Oracle
