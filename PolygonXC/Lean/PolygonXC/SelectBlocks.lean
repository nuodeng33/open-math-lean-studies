module

public import PolygonXC.SelectES
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Pigeonhole

/-! Extract blocks with common directions from a sequence of disjoint intervals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Selection

private lemma separate {i j a t : ℕ} (hij : i < j) (ha : a < t) :
    i * t + a < j * t := by
  calc
    i * t + a < i * t + t := Nat.add_lt_add_left ha _
    _ = (i + 1) * t := (Nat.succ_mul i t).symm
    _ ≤ j * t := Nat.mul_le_mul_right _ hij

private lemma separate' {i j a t : ℕ} (hij : i < j) (ha : a < t) (b : ℕ) :
    i * t + a < j * t + b :=
  (separate hij ha).trans_le (Nat.le_add_right _ _)

/-- The first eight times k intervals suffice. In each interval the three statistics
are horizontal extent, slope extent and their product. -/
theorem blocks {n m k N : ℕ} (x s : Fin n → ℝ) (hN : 65536 < N)
    (hn : 8 * k * N * (m + 2) ≤ n) :
    ∃ b : Samples n m k, Spread x s b := by
  let p (i : Fin (8 * k)) (j : Fin N) (a : Fin (m + 2)) : Fin n :=
    ⟨(i.val * N + j.val) * (m + 2) + a.val,
      (separate (separate i.isLt j.isLt) a.isLt).trans_le hn⟩
  let X (i : Fin (8 * k)) (j : Fin N) := x (p i j ⊤) - x (p i j ⊥)
  let S (i : Fin (8 * k)) (j : Fin N) := s (p i j ⊤) - s (p i j ⊥)
  let H (i : Fin (8 * k)) (j : Fin N) := X i j * S i j
  choose dir f hf hdir using fun i => five (X i) (S i) (H i) hN
  obtain ⟨d, hd⟩ := Fintype.exists_le_card_fiber_of_mul_le_card dir
    (n := k) (by rw [direction_card, Fintype.card_fin])
  let A := Finset.univ.filter fun i => dir i = d
  let g : Fin k ↪o Fin (8 * k) := A.orderEmbOfCardLe hd
  have hg (i : Fin k) : dir (g i) = d :=
    (Finset.mem_filter.mp (A.orderEmbOfCardLe_mem hd i)).2
  have cmp (i : Fin k) (a b : Fin 5) (hab : a ≤ b) :
      Agree (X (g i)) (S (g i)) (H (g i)) d (f (g i) a) (f (g i) b) := by
    rw [← hg i]
    exact hdir _ _ _ hab
  let B : Samples n m k := fun i j => p (g i) (f (g i) j)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a b hab
    exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) _)
  · intro i j j' hj a b
    have h := Nat.add_lt_add_left (Fin.lt_def.mp (hf (g i) hj)) ((g i).val * N)
    exact Fin.mk_lt_mk.mpr (separate' h a.isLt b.val)
  · intro i i' hi j j' a b
    have h := separate' (Fin.lt_def.mp (g.strictMono hi)) (f (g i) j).isLt (f (g i') j').val
    exact Fin.mk_lt_mk.mpr (separate' h a.isLt b.val)
  · exact signed_same d.1 fun i a b hab => (cmp i a b hab).1
  · exact signed_same d.2.1 fun i a b hab => (cmp i a b hab).2.1
  · exact signed_same d.2.2 fun i a b hab => (cmp i a b hab).2.2

/-- The selected middle blocks have no repeated row indices. -/
theorem middle_injective {n m k : ℕ} {x s : Fin n → ℝ} {b : Samples n m k}
    (h : Spread x s b) :
    Function.Injective (fun u : Fin k × Fin (m + 2) => b u.1 2 u.2) := by
  rintro ⟨i, a⟩ ⟨j, c⟩ (he : b i 2 a = b j 2 c)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim ((h.apart i j hij 2 2 a c).ne he)
  · exact Prod.ext rfl ((h.inside i 2).injective he)
  · exact False.elim ((h.apart j i hji 2 2 c a).ne he.symm)

end PolygonXC.Selection
