module

public import PolygonXC.Choose
public import PolygonXC.Normalize
public import PolygonXC.Gap
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Pigeonhole

/-! Extract disjoint blocks sharing one of the six local patterns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Blocks

private lemma separate {i j a t : ℕ} (hij : i < j) (ha : a < t) :
    i * t + a < j * t := by
  calc
    i * t + a < i * t + t := Nat.add_lt_add_left ha _
    _ = (i + 1) * t := (Nat.succ_mul i t).symm
    _ ≤ j * t := Nat.mul_le_mul_right _ hij

private lemma separate' {i j a t : ℕ} (hij : i < j) (ha : a < t) (b : ℕ) :
    i * t + a < j * t + b :=
  (separate hij ha).trans_le (Nat.le_add_right _ _)

/-- Four auxiliary positions need just two endpoint samples each. Every possible
    centre belongs to positions 2 through 11 and receives all m+2 samples. -/
private def rankBefore (j : ℕ) := min (j - 2) 10

private def offset {m : ℕ} (j : Fin 14) (u : Fin (m + 2)) : ℕ :=
  2 * j.val + m * rankBefore j.val +
    if 2 ≤ j.val ∧ j.val ≤ 11 then u.val else min u.val 1

private lemma offset_before {m : ℕ} {j : Fin 14} {b : ℕ} (h : j.val < b)
    (u : Fin (m + 2)) : offset j u < 2 * b + m * rankBefore b := by
  unfold offset
  split
  · have hr : rankBefore j.val + 1 ≤ rankBefore b := by unfold rankBefore; omega
    have hm := Nat.mul_le_mul_left m hr
    rw [Nat.mul_succ] at hm
    omega
  · have hr : rankBefore j.val ≤ rankBefore b := by unfold rankBefore; omega
    have hm := Nat.mul_le_mul_left m hr
    omega

private lemma offset_lt {m : ℕ} (j : Fin 14) (u : Fin (m + 2)) :
    offset j u < 10 * (m + 2) + 8 := by
  have he : 2 * 14 + m * rankBefore 14 = 10 * (m + 2) + 8 := by
    rw [show rankBefore 14 = 10 by decide]
    omega
  exact (offset_before j.isLt u).trans_eq he

private lemma middle_range {f : Fin 5 → Fin 14} (hf : StrictMono f) :
    2 ≤ (f 2).val ∧ (f 2).val ≤ 11 := by
  have h₀ := hf (by decide : (0 : Fin 5) < 1)
  have h₁ := hf (by decide : (1 : Fin 5) < 2)
  have h₂ := hf (by decide : (2 : Fin 5) < 3)
  have h₃ := hf (by decide : (3 : Fin 5) < 4)
  omega

structure Separated {n m k : ℕ} (x s : Fin n → ℝ) (b : Samples n m k) : Prop where
  inside : ∀ i, StrictMono (b i 2)
  ends : ∀ i j, b i j ⊥ < b i j ⊤
  between : ∀ i j j', j < j' → ∀ a a', b i j a < b i j' a'
  apart : ∀ i i', i < i' → ∀ j j' a a', b i j a < b i' j' a'
  ready : ∃ d, ∀ i, Suitable d (extent x b i) (extent s b i)

/-- Select one block from each group of ten candidates, then keep a common colour. -/
theorem blocks {n m k : ℕ} (x s : Fin n → ℝ)
    (hx : StrictMono x) (hs : StrictMono s)
    (hn : 6 * k * (10 * (m + 2) + 8) ≤ n) :
    ∃ b : Samples n m k, Separated x s b := by
  let p (i : Fin (6 * k)) (j : Fin 14) (a : Fin (m + 2)) : Fin n :=
    ⟨i.val * (10 * (m + 2) + 8) + offset j a, (separate i.isLt (offset_lt j a)).trans_le hn⟩
  let X (i : Fin (6 * k)) (j : Fin 14) := x (p i j ⊤) - x (p i j ⊥)
  let S (i : Fin (6 * k)) (j : Fin 14) := s (p i j ⊤) - s (p i j ⊥)
  have hlt (i : Fin (6 * k)) (j : Fin 14) : p i j ⊥ < p i j ⊤ := by
    apply Fin.mk_lt_mk.mpr
    apply Nat.add_lt_add_left
    unfold offset
    apply Nat.add_lt_add_left
    split
    · exact Fin.lt_def.mp (show (⊥ : Fin (m + 2)) < ⊤ from bot_lt_top)
    · change min 0 1 < min (m + 1) 1
      omega
  choose dir f hf hdir using fun i =>
    choose_five (X i) (S i) (fun j => sub_pos.mpr (hx (hlt i j)))
      (fun j => sub_pos.mpr (hs (hlt i j)))
  obtain ⟨d, hd⟩ := Fintype.exists_le_card_fiber_of_mul_le_card dir
    (n := k) (by simp [Colour])
  let A := Finset.univ.filter fun i => dir i = d
  let g : Fin k ↪o Fin (6 * k) := A.orderEmbOfCardLe hd
  have hg (i : Fin k) : dir (g i) = d :=
    (Finset.mem_filter.mp (A.orderEmbOfCardLe_mem hd i)).2
  let B : Samples n m k := fun i j => p (g i) (f (g i) j)
  refine ⟨B, ?_, fun i j => hlt _ _, ?_, ?_, d, ?_⟩
  · intro i a b hab
    apply Fin.mk_lt_mk.mpr
    apply Nat.add_lt_add_left
    unfold offset
    rw [ite_eq_left (middle_range (hf (g i))), ite_eq_left (middle_range (hf (g i)))]
    exact Nat.add_lt_add_left (Fin.lt_def.mp hab) _
  · intro i j j' hj a b
    apply Fin.mk_lt_mk.mpr
    apply Nat.add_lt_add_left
    exact (offset_before (Fin.lt_def.mp (hf (g i) hj)) a).trans_le (Nat.le_add_right _ _)
  · intro i i' hi j j' a b
    exact Fin.mk_lt_mk.mpr (separate' (Fin.lt_def.mp (g.strictMono hi))
      (offset_lt (f (g i) j) a) (offset (f (g i') j') b))
  · intro i
    rw [← hg i]
    exact hdir (g i)

/-- The selected middle blocks have no repeated row indices. -/
theorem middle_injective {n m k : ℕ} {x s : Fin n → ℝ} {b : Samples n m k}
    (h : Separated x s b) :
    Function.Injective (fun u : Fin k × Fin (m + 2) => b u.1 2 u.2) := by
  rintro ⟨i, a⟩ ⟨j, c⟩ (he : b i 2 a = b j 2 c)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim ((h.apart i j hij 2 2 a c).ne he)
  · exact Prod.ext rfl ((h.inside i).injective he)
  · exact False.elim ((h.apart j i hji 2 2 c a).ne he.symm)

/-- The compact dictionary uses five columns per block and one per shared label. -/
theorem bounded_rows {n m k : ℕ} {x y s : Fin n → ℝ} {b : Samples n m k}
    (hc : Chain x y) (hs : Supports x y s) (hb : Separated x s b) :
    Width (fun (u : Fin k × Fin (m + 2)) (l : Lines x y) =>
      lowerSlack x y (b u.1 2 u.2) l) (m + 2 + 5 * k + 1) := by
  let p : Axis (Fin n) := ⟨x, y, s, hc.mono, hs.1, hs.2⟩
  let q : Frame (Fin n) (Fin k) :=
    { L := fun i j => b i j ⊥
      R := fun i j => b i j ⊤
      strict := hb.ends
      next := fun i j j' h => hb.between i j j' h ⊤ ⊥
      apart := fun i i' h j j' => hb.apart i i' h j j' ⊤ ⊥ }
  let row : Fin k × Fin (m + 2) → Fin n := fun u => b u.1 2 u.2
  have hr (u : Fin k × Fin (m + 2)) : q.Has u.1 (row u) :=
    ⟨(hb.inside u.1).monotone bot_le, (hb.inside u.1).monotone le_top⟩
  obtain ⟨d,hd⟩ := hb.ready
  choose β hβ hcmp using fun u : Fin (m + 2) =>
    q.suitable_scale p (fun i => row (i,u)) (fun i => hr (i,u)) d hd
  let α : Fin k × Fin (m + 2) → ℝ := fun u => β u.2 u.1
  have ha : Share.Scales p q row α :=
    ⟨fun u => hβ u.2 u.1, fun i u r h => hcmp u.2 i u.1 r h⟩
  exact compact_width p q row α hr ha (by simp only [Fintype.card_fin]; omega)

end PolygonXC.Blocks
