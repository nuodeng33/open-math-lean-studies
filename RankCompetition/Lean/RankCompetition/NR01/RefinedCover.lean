module

public import RankCompetition.NR01.Support

/-!
Indexed refined rectangle coverings, following the definition
of Engel, Kalinowski and Schymura, arXiv 2610.11950v1.
The refinement asks for two indices in the union of the two
incidence lists whenever the diagonal product is larger.
We use the stronger condition of two indices at every positive entry.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

structure Family (n : ℕ) (I : Type) where
  row : Fin n → I → Prop
  col : Fin n → I → Prop

variable {I J : Type} {A : Fin n → Fin n → ℝ}

def Family.hits (R : Family n I) (i j : Fin n) (a : I) := R.row i a ∧ R.col j a

structure Covers (R : Family n I) (A : Fin n → Fin n → ℝ) : Prop where
  valid : ∀ i j a, R.hits i j a → A i j ≠ 0
  support : ∀ i j, A i j ≠ 0 → ∃ a, R.hits i j a
  refinement : ∀ i j p q, A i p * A j q > A i q * A j p →
    ∃ a b, a ≠ b ∧ (R.hits i p a ∨ R.hits j q a) ∧ (R.hits i p b ∨ R.hits j q b)

structure Double (R : Family n I) (A : Fin n → Fin n → ℝ) : Prop where
  valid : ∀ i j a, R.hits i j a → A i j ≠ 0
  two : ∀ i j, A i j ≠ 0 → ∃ a b, a ≠ b ∧ R.hits i j a ∧ R.hits i j b

theorem Double.covers {R : Family n I} (h : Double R A) (ha : ∀ i j, 0 ≤ A i j) :
    Covers R A := by
  refine ⟨h.valid,?_,?_⟩
  · intro i j hne
    obtain ⟨a,_,_,hh,_⟩ := h.two i j hne
    exact ⟨a,hh⟩
  intro i j p q he
  have hp := lt_of_le_of_lt (mul_nonneg (ha i q) (ha j p)) he
  obtain ⟨a,b,hab,h₁,h₂⟩ := h.two i p (left_ne_zero_of_mul hp.ne')
  exact ⟨a,b,hab,.inl h₁,.inl h₂⟩

def Family.pull (R : Family n I) (f : J → I) : Family n J :=
  ⟨fun i a => R.row i (f a),fun j a => R.col j (f a)⟩

theorem Double.pull {R : Family n I} (h : Double R A) (e : J ≃ I) :
    Double (R.pull e) A := by
  refine ⟨fun i j a => h.valid i j (e a),?_⟩
  intro i j hne
  obtain ⟨a,b,hab,h₁,h₂⟩ := h.two i j hne
  refine ⟨e.symm a,e.symm b,e.symm.injective.ne hab,?_,?_⟩
  · simpa only [Family.hits,Family.pull,Equiv.apply_symm_apply] using h₁
  simpa only [Family.hits,Family.pull,Equiv.apply_symm_apply] using h₂

def rrcb (A : Fin n → Fin n → ℝ) := sInf {r : ℕ | ∃ R : Family n (Fin r), Covers R A}

theorem upper_of_double {R : Family n I} [Fintype I] (ha : ∀ i j, 0 ≤ A i j)
    (h : Double R A) : rrcb A ≤ Fintype.card I :=
  Nat.sInf_le (s := {r : ℕ | ∃ R : Family n (Fin r), Covers R A})
    ⟨_,(h.pull (Fintype.equivFin I).symm).covers ha⟩

end RankCompetition.NR01.Refined
