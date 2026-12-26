module

public import RankCompetition.NR01.RefinedBounds

/-!
At a fixed number of labels one may remove an occurrence of a
row from one of two duplicate rectangles. The entries that lose
this label all have the same first index, so they cannot form
a strict minor together.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

variable {I : Type} {A : Fin n → Fin n → ℝ} {R : Family n I}

def Same (R : Family n I) (a b : I) := ∀ i j, R.hits i j a ↔ R.hits i j b

def cut (R : Family n I) (x : Fin n) (a : I) : Family n I where
  row i k := R.row i k ∧ (i ≠ x ∨ k ≠ a)
  col := R.col

theorem survives {a k : I} {i j x : Fin n} (h : R.hits i j k)
    (he : i ≠ x ∨ k ≠ a) : (cut R x a).hits i j k :=
  ⟨⟨h.1,he⟩,h.2⟩

theorem cut_valid {a b : I} (hab : a ≠ b) (he : Same R a b) (x : Fin n)
    (h : Covers R A) (hn : ∀ i j, 0 ≤ A i j) : Covers (cut R x a) A := by
  have support (i j : Fin n) (hp : A i j ≠ 0) : ∃ k, (cut R x a).hits i j k := by
    obtain ⟨k,hk⟩ := h.support i j hp
    by_cases ha : k = a
    · subst k
      exact ⟨b,survives ((he i j).mp hk) (.inr hab.symm)⟩
    exact ⟨k,survives hk (.inr ha)⟩
  refine ⟨fun i j k hk => h.valid i j k ⟨hk.1.1,hk.2⟩,support,?_⟩
  intro i j p q hm
  obtain ⟨s,t,hst,hs,ht⟩ := h.refinement i j p q hm
  have h₀ := lt_of_le_of_lt (mul_nonneg (hn i q) (hn j p)) hm
  obtain ⟨u,hu⟩ := support i p (left_ne_zero_of_mul h₀.ne')
  obtain ⟨v,hv⟩ := support j q (right_ne_zero_of_mul h₀.ne')
  by_contra hx
  have only (k : I) (hk : (cut R x a).hits i p k ∨ (cut R x a).hits j q k) : k=u := by
    by_contra ht
    exact hx ⟨k,u,ht,hk,.inl hu⟩
  have prev (k : I) (hk : R.hits i p k ∨ R.hits j q k) : k = a ∨ k = u := by
    by_cases hka : k = a
    · exact .inl hka
    exact .inr (only k (hk.imp (fun h => survives h (.inr hka))
      (fun h => survives h (.inr hka))))
  have lost : R.hits i p a ∨ R.hits j q a := by
    rcases prev s hs with h|h
    · subst s; exact hs
    rcases prev t ht with g|g
    · subst t; exact ht
    exact (hst (h.trans g.symm)).elim
  have bu := only b (lost.imp (fun h => survives ((he i p).mp h) (.inr hab.symm))
    (fun h => survives ((he j q).mp h) (.inr hab.symm)))
  have vu := only v (.inr hv)
  subst u
  subst v
  have h₁ : R.hits i p a := (he _ _).mpr ⟨hu.1.1,hu.2⟩
  have h₂ : R.hits j q a := (he _ _).mpr ⟨hv.1.1,hv.2⟩
  have hi : i = x := by
    by_contra hf
    exact hab (only a (.inl (survives h₁ (.inl hf))))
  have hj : j = x := by
    by_contra hf
    exact hab (only a (.inr (survives h₂ (.inl hf))))
  rw [hi,hj,mul_comm] at hm
  exact (lt_irrefl _ hm)

end RankCompetition.NR01.Refined
