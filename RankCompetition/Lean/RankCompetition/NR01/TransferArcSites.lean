module

public import RankCompetition.NR01.TransferArcRotation
public import RankCompetition.NR01.TransferArcGraph

/-! A cut at any site gives a diagram of the tight cells in
linear order. The row and column weights become one function
on the interleaved sites. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open Diagonals

variable {n : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n

def first (t : ℕ) (p : Cell n) := low n t (lowerSite p) (upperSite p)
def last (t : ℕ) (p : Cell n) := high n t (lowerSite p) (upperSite p)

def arrows (T : Finset (Cell n)) (t x y : ℕ) := ∃ p ∈ T, first t p = x ∧ last t p = y

def row (t : ℕ) (i : Fin n) := shift n t (2*i.val+1)
def col (t : ℕ) (i : Fin n) := shift n t (2*i.val)

def layout (n t : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (row t) (col t)

variable {t : ℕ}

lemma layout_inj (ht : t < 2*n) : Function.Injective (layout n t) := by
  intro a b he
  have h₁ (i : Fin n) : 2*i.val + 1 < 2*n := by omega
  have h₂ (i : Fin n) : 2*i.val < 2*n := by omega
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have := shift_eq ht (h₁ i) (h₁ j) he
      exact congrArg Sum.inl (by omega)
    | inr j =>
      have := shift_eq ht (h₁ i) (h₂ j) he
      omega
  | inr i =>
    cases b with
    | inr j =>
      have := shift_eq ht (h₂ i) (h₂ j) he
      exact congrArg Sum.inr (by omega)
    | inl j =>
      have := shift_eq ht (h₂ i) (h₁ j) he
      omega

lemma siting (t) (p : Cell n) :
    (first t p = row t p.1 ∧ last t p = col t p.2) ∨
    (first t p = col t p.2 ∧ last t p = row t p.1) := by
  unfold first last row col low high lowerSite upperSite
  rcases le_total (2*p.1.val+1) (2*p.2.val) with h|h
  · rw [min_eq_left h,max_eq_right h]
    omega
  rw [min_eq_right h,max_eq_left h]
  omega

lemma endpoint (t z : ℕ) (p : Cell n) :
    (first t p = z ∨ last t p = z) ↔ (row t p.1 = z ∨ col t p.2 = z) := by
  rcases siting t p with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  tauto

lemma unique_ends (ht : t < 2*n) {p q : Cell n} (hl : first t p = first t q)
    (hr : last t p = last t q) : p = q := by
  have h₁ := (endpoint t (row t p.1) q).mp (by rw [← hl,← hr,endpoint];exact Or.inl rfl)
  have h₂ := (endpoint t (col t p.2) q).mp (by rw [← hl,← hr,endpoint];exact Or.inr rfl)
  have hi := layout_inj ht
  apply Prod.ext
  · rcases h₁ with he|he
    · exact (Sum.inl.inj (hi (a₁ := Sum.inl q.1) (a₂ := Sum.inl p.1) he)).symm
    exact (Sum.inr_ne_inl (hi (a₁ := Sum.inr q.2) (a₂ := Sum.inl p.1) he)).elim
  rcases h₂ with he|he
  · exact (Sum.inl_ne_inr (hi (a₁ := Sum.inl q.1) (a₂ := Sum.inr p.2) he)).elim
  exact (Sum.inr.inj (hi (a₁ := Sum.inr q.2) (a₂ := Sum.inr p.2) he)).symm

lemma assign (ht : t < 2*n) (u v : Fin n → ℝ) :
    ∃ w : ℕ → ℝ, ∀ p : Cell n, w (first t p)*w (last t p) = u p.1 * v p.2 := by
  let w := Function.extend (layout n t) (Sum.elim u v) (fun _ => (0 : ℝ))
  have h₁ (i : Fin n) : w (row t i) = u i :=
    (layout_inj ht).extend_apply (Sum.elim u v) _ (Sum.inl i)
  have h₂ (i : Fin n) : w (col t i) = v i :=
    (layout_inj ht).extend_apply (Sum.elim u v) _ (Sum.inr i)
  refine ⟨w,fun p => ?_⟩
  rcases siting t p with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb,h₁,h₂]
  exact mul_comm _ _

end RankCompetition.NR01.Transfer.Arc
