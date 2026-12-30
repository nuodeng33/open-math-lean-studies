module

public import LogRank.TileHalfBase
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A logarithmic scale for all integer subgroups at once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

/-- Weak stability, phrased directly on independent tuples. -/
def Weak (L : Submodule ℤ E) : Prop :=
  ∀ {n : ℕ} (b : Fin n → E), (∀ i, b i ∈ L) → LinearIndependent ℝ b → 1 ≤ mass b

theorem Weak.down (h : Weak L) (hp : P ≤ L) : Weak P :=
  fun b hb => h b (fun i => hp (hb i))

def dim (L : Submodule ℤ E) : ℕ := Module.finrank ℝ (Submodule.span ℝ (L : Set E))

def bids (L : Submodule ℤ E) (j : ℕ) : Set ℝ :=
  {t | ∃ (n : ℕ) (b : Fin n → E), (∀ i, b i ∈ L) ∧ LinearIndependent ℝ b ∧
      t = (n:ℝ) * (j * log 2) - log (mass b)}

def price (L : Submodule ℤ E) (j : ℕ) := sSup (bids L j)

theorem zero_bid (L : Submodule ℤ E) (j : ℕ) : 0 ∈ bids L j := by
  refine ⟨0,fun _ => 0,fun _ => L.zero_mem,linearIndependent_empty_type,?_⟩
  simp [mass]

theorem bids_exist (L : Submodule ℤ E) (j : ℕ) : (bids L j).Nonempty :=
  ⟨_,zero_bid L j⟩

variable [FiniteDimensional ℝ E]

theorem dim_le (hp : P ≤ L) : dim P ≤ dim L :=
  Submodule.finrank_mono (Submodule.span_mono (show (P : Set E) ⊆ L from hp))

theorem independent_le {b : Fin n → E} (h : ∀ i, b i ∈ L)
    (hl : LinearIndependent ℝ b) : n ≤ dim L := by
  have hu := Submodule.finrank_mono (Submodule.span_mono (R := ℝ)
    (show Set.range b ⊆ L by rintro _ ⟨i,rfl⟩; exact h i))
  rwa [finrank_span_eq_card hl, Fintype.card_fin] at hu

theorem Weak.upper (h : Weak L) (j : ℕ) :
    ∀ s ∈ bids L j, s ≤ (dim L:ℝ) * (j * log 2) := by
  rintro s ⟨n,b,hb,hl,rfl⟩
  exact (sub_le_self _ (log_nonneg (h b hb hl))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (independent_le hb hl)) (by positivity))

theorem Weak.bdd (h : Weak L) (j : ℕ) : BddAbove (bids L j) :=
  ⟨_,fun {_} hb => h.upper j _ hb⟩

theorem Weak.price_le (h : Weak L) (j : ℕ) :
    price L j ≤ (dim L:ℝ) * (j * log 2) :=
  csSup_le (bids_exist _ _) (h.upper j)

theorem Weak.price_nn (h : Weak L) (j : ℕ) : 0 ≤ price L j :=
  le_csSup (h.bdd j) (zero_bid _ _)

theorem Weak.bid (h : Weak L) (j : ℕ) {b : Fin n → E} (hb : ∀ i, b i ∈ L)
    (hl : LinearIndependent ℝ b) :
    (n:ℝ) * (j * log 2) - log (mass b) ≤ price L j :=
  le_csSup (h.bdd j) ⟨n,b,hb,hl,rfl⟩

end LogRank.Tile
