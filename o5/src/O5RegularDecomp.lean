module

public import O5Decompose
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! Occurrence count of each actual irreducible representation in the
regular character decomposition is precisely its dimension. -/
open CategoryTheory CategoryTheory.Limits
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

theorem charpair_characters (V W : FDRep ℂ G) [Simple V] [Simple W] :
    charPair V.character W.character =
      if V.character = W.character then (1:ℂ) else 0 := by
  classical
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h1 (X Y : FDRep ℂ G) [Simple X] [Simple Y] :
      charPair X.character Y.character = if Nonempty (X ≅ Y) then (1:ℂ) else 0 := by
    simpa only [charPair, Nat.card_eq_fintype_card, Nat.cast_one, Nat.cast_zero] using
      FDRep.char_orthonormal X Y
  by_cases h : Nonempty (V ≅ W)
  · have he := FDRep.char_iso h.some
    rw [if_pos he,h1,if_pos h]
  · have he : V.character ≠ W.character := fun eq => by
      have h' := h1 V W
      rw [eq,h1,if_pos ⟨Iso.refl W⟩,if_neg h] at h'
      exact one_ne_zero h'
    rw [if_neg he,h1,if_neg h]

theorem charpair_add (φ ψ θ : G → ℂ) :
    charPair (φ+ψ) θ = charPair φ θ + charPair ψ θ := by
  unfold charPair
  simp_rw [Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]

theorem charpair_zero (ψ : G → ℂ) : charPair 0 ψ = 0 := by simp [charPair]

theorem charpair_regular [DecidableEq G] (W : FDRep ℂ G) :
    charPair (regular G).character W.character = (Module.finrank ℂ W : ℂ) := by
  classical
  unfold charPair
  simp_rw [regular_char,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ 1),inv_one,FDRep.char_one,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

theorem decomp_count (L : List (FDRep ℂ G)) (hL : ∀ W ∈ L, Simple W)
    (W : FDRep ℂ G) [Simple W] :
    charPair (L.map FDRep.character).sum W.character =
      ((L.filter (fun V => @decide (V.character = W.character) (Classical.propDecidable _))).length : ℂ) := by
  classical
  induction L with
  | nil => simp [charpair_zero]
  | cons x L ih =>
    haveI : Simple x := hL x (List.mem_cons_self)
    have hL' : ∀ V ∈ L, Simple V := fun v hv => hL v (List.mem_cons_of_mem _ hv)
    simp only [List.map_cons,List.sum_cons,charpair_add,charpair_characters,ih hL']
    by_cases h : x.character = W.character
    · simp [h,add_comm]
    · simp [h]

theorem regular_decomp :
    ∃ L : List (FDRep ℂ G), (∀ W ∈ L, Simple W) ∧
      (L.map FDRep.character).sum = (regular G).character ∧
      ∀ W : FDRep ℂ G, Simple W →
        (L.filter (fun V => @decide (V.character = W.character) (Classical.propDecidable _))).length =
          Module.finrank ℂ W := by
  classical
  obtain ⟨L,hL,hC⟩ := decompose (regular G)
  refine ⟨L,hL,hC,?_⟩
  intro W hw
  letI := hw
  have he := (decomp_count L hL W).symm
  rw [hC,charpair_regular] at he
  exact_mod_cast he
end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.regular_decomp
