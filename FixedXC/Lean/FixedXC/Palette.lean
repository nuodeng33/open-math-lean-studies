module

public import FixedXC.Thin
public import Mathlib.Data.Fintype.Pi

/-!
A single colouring handles all possible ranks of the extracted list.
The colours record a sign and a comparison vector for every coordinate
restriction, with shorter tuples filled by unused trailing rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Thinning

variable {r m n k t : ℕ}

/-- The coordinate map need not be assumed injective when specifying the palette. -/
abbrev Palette (r : ℕ) :=
  (j : Fin (r+1)) → (Fin j.val → Fin r) →
    (Bool × Bool) × (Fin j.val → Fin j.val → Bool)

theorem palette_card (r : ℕ) : Fintype.card (Palette r) =
    ∏ j : Fin (r+1), (4 * 2^(j.val*j.val)) ^ (r ^ j.val) := by
  unfold Palette
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, pow_mul]

/-- Retain the initial rows before the spare positions. -/
def core (m t : ℕ) : Fin m ↪o Fin (m+t) := Fin.castLEOrderEmb (by omega)

private def fill (e : Fin k ↪o Fin m) (i : Fin t) : Fin (m+t) :=
  if h : i.val < k then core m t (e ⟨i.val, h⟩) else ⟨m + (i.val-k), by omega⟩

private def pad (t : ℕ) (e : Fin k ↪o Fin m) : Fin t ↪o Fin (m+t) :=
  OrderEmbedding.ofStrictMono (fill e) (by
    intro i j hij
    simp only [fill]
    split_ifs with hi hj hj
    · exact (core m t).strictMono (e.strictMono hij)
    · change (e ⟨i.val, hi⟩).val < m + (j.val - k)
      exact lt_of_lt_of_le (e ⟨i.val, hi⟩).isLt (Nat.le_add_right m _)
    · omega
    · simp only [Fin.mk_lt_mk]
      omega)

private theorem pad_eq (h : k ≤ t) (e : Fin k ↪o Fin m) :
    (Fin.castLEOrderEmb h).trans (pad t e) = e.trans (core m t) := by
  ext i
  change (fill e (Fin.castLEOrderEmb h i)).val = _
  simp [fill, core]

def projectRows (P : Fin n → Row r) (a : Fin k → Fin r) : Fin n → Row k :=
  fun i j ↦ P i (a j)

def record (P : Fin n → Row r) (t : Fin (r+2) ↪o Fin n) : Palette r :=
  fun j a ↦
    (signPair (Matrix.of (projectRows P a ∘ ((Fin.castLEOrderEmb (by omega)).trans t))).det,
      colour (projectRows P a ∘ ((Fin.castLEOrderEmb (by omega)).trans t)))

def UniformRank (P : Fin n → Row r) : Prop :=
  ∀ k : ℕ, k ≤ r → ∀ a : Fin k → Fin r,
    (∀ i j : Fin k ↪o Fin n, signPair (Matrix.of (projectRows P a ∘ i)).det =
      signPair (Matrix.of (projectRows P a ∘ j)).det) ∧
    (∀ i j : Fin (k+2) ↪o Fin n, colour (projectRows P a ∘ i) =
      colour (projectRows P a ∘ j))

theorem all_ranks (P : Fin n → Row r)
    (hN : Ramsey.bound (m+(r+2)) (Fintype.card (Palette r)) (r+2) ≤ n) :
    ∃ v : Fin m ↪o Fin n, UniformRank (P ∘ v) := by
  obtain ⟨v, hv⟩ := Ramsey.explicit hN (record P)
  refine ⟨(core m (r+2)).trans v, fun k hk a ↦ ?_⟩
  let z : Fin (r+1) := ⟨k, by omega⟩
  have hh (i j : Fin (r+2) ↪o Fin (m+(r+2))) :=
    congrFun (congrFun (hv i j) z) a
  constructor
  · intro i j
    have H := congrArg Prod.fst (hh (pad (r+2) i) (pad (r+2) j))
    have hkr : k ≤ r+2 := by omega
    change signPair (Matrix.of (projectRows P a ∘
      (((Fin.castLEOrderEmb hkr).trans (pad (r+2) i)).trans v))).det =
      signPair (Matrix.of (projectRows P a ∘
      (((Fin.castLEOrderEmb hkr).trans (pad (r+2) j)).trans v))).det at H
    rw [pad_eq, pad_eq] at H
    exact H
  · intro i j
    have H := congrArg Prod.snd (hh (pad (r+2) i) (pad (r+2) j))
    have hkr : k+2 ≤ r+2 := by omega
    change colour (projectRows P a ∘
      (((Fin.castLEOrderEmb hkr).trans (pad (r+2) i)).trans v)) =
      colour (projectRows P a ∘
      (((Fin.castLEOrderEmb hkr).trans (pad (r+2) j)).trans v)) at H
    rw [pad_eq, pad_eq] at H
    exact H

end FixedXC.Thinning
