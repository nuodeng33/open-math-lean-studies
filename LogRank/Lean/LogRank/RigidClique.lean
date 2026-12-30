module

public import LogRank.RigidCliqueDual
public import LogRank.RigidCliqueRows
public import LogRank.RigidGraph
public import LogRank.LayersPrice

/-! The quadratic deficit on one side bounds the number of edges in
the other side's lower family. Describing a column then takes the
square root of twice the deficit, plus an address and an orientation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rigid

open Finset Matrix Module Layers Layers.Split LogRankConjecture

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

private theorem two_layers {n : ℕ} (F : Finset (Finset (Fin n))) :
    mass F 1 + (F.filter fun a => a.card = 2).card = mass F 2 := by
  have he : F.filter (fun a => a.card ≤ 1) ∪ F.filter (fun a => a.card = 2) =
      F.filter (fun a => a.card ≤ 2) := by
    ext a
    by_cases ha : a ∈ F
    · simp only [mem_union, mem_filter, ha, true_and]
      omega
    · simp [ha]
  have hd : Disjoint (F.filter fun a => a.card ≤ 1) (F.filter fun a => a.card = 2) := by
    apply disjoint_left.mpr
    intro a ha hb
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  rw [mass, mass, ← card_union_of_disjoint hd, he]

omit [Nonempty Y] [Nonempty X] in
private theorem transpose_rank (f : X → Y → Bool) :
    (Paths.signed (Function.swap f)).rank = (Paths.signed f).rank :=
  Matrix.rank_transpose (Paths.signed f)

theorem opposite_staircase (f : X → Y → Bool) :
    ∃ F : Finset (Finset (Fin ((Paths.signed f).rank - 1))),
      lower F ∧ mass F 1 = (Paths.signed f).rank ∧
      (F.filter fun a => a.card = 2).card ≤ deficiency f ∧
      ∀ d, finrank ℝ (Halo.degree (Function.swap f) d) = mass F d := by
  have hs : 1 ≤ (Paths.signed f).rank :=
    (degree_pos f 1).trans_eq (first_layer f)
  obtain ⟨F, hF, hm⟩ := staircase hs (transpose_rank f).le
  have h1 : mass F 1 = (Paths.signed f).rank :=
    (hm 1).symm.trans ((first_layer (Function.swap f)).trans (transpose_rank f))
  refine ⟨F, hF, h1, ?_, hm⟩
  have h2 := (hm 2).symm.trans_le (transpose_width f)
  change mass F 2 ≤ _ at h2
  rw [← two_layers, h1] at h2
  exact Nat.le_of_add_le_add_left h2

theorem clique_columns (f : X → Y → Bool) :
    Fintype.card (Set.range (Function.swap f)) ≤
      2 * (1 + ((Paths.signed f).rank - 1) * 2 ^ Nat.sqrt (2 * deficiency f)) := by
  obtain ⟨F, hF, _, he, hm⟩ := opposite_staircase f
  have hd (d : ℕ) : finrank ℝ (Halo.degree (Function.swap f) d) ≤ F.card :=
    (hm d).trans_le (card_filter_le _ _)
  apply (row_layers (Function.swap f)).trans
  apply (Nat.add_le_add (hd _) (hd _)).trans
  rw [← two_mul]
  apply Nat.mul_le_mul_left
  apply (clique_bound hF).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ he)))) _

theorem clique_protocol (f : X → Y → Bool) :
    Computes f (Nat.clog 2 (Paths.signed f).rank + Nat.sqrt (2 * deficiency f) + 2) := by
  apply computes_column_count
  apply (clique_columns f).trans
  let s := (Paths.signed f).rank
  let d := Nat.sqrt (2 * deficiency f)
  have hs : 1 ≤ s := (degree_pos f 1).trans_eq (first_layer f)
  change 2 * (1 + (s - 1) * 2 ^ d) ≤ 2 ^ (Nat.clog 2 s + d + 1)
  rw [pow_succ, pow_add, Nat.mul_comm 2]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 2 ^ d + (s - 1) * 2 ^ d :=
      Nat.add_le_add_right (Nat.one_le_pow d 2 (by decide)) _
    _ = s * 2 ^ d := by
      rw [← one_add_mul, Nat.add_sub_of_le hs]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) s)

end LogRank.Rigid
