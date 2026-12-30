module

public import LogRank.HaloDegreeStep
import LogRank.RowCodes
import Mathlib.Data.Finset.Powerset

/-! Choose a basis of genuine sign columns. Each multiplication toggles one index, so
the degree bound on supports retains the parity of the original product. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix LogRankConjecture
variable {X Y : Type} {n r d : ℕ} {f : X → Y → Bool}

private def packs (n d : ℕ) : Finset (Finset (Fin n)) :=
  ((range (min d n + 1)).filter (fun i => i % 2 = d % 2)).biUnion fun i =>
    powersetCard i univ

private theorem packs_mem {s : Finset (Fin n)} :
    s ∈ packs n d ↔ s.card ≤ d ∧ s.card % 2 = d % 2 := by
  have hn : s.card ≤ n := by simpa using card_le_univ s
  simp only [packs, mem_biUnion, mem_filter, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨i, ⟨hi, hp⟩, _, he⟩
    omega
  · rintro ⟨hi, hp⟩
    exact ⟨s.card, ⟨by omega, hp⟩, subset_univ _, rfl⟩

private theorem packs_count (hn : n ≤ r + 1) (d : ℕ) :
    (packs n d).card ≤ count r d := by
  unfold packs count
  refine card_biUnion_le.trans ?_
  simp only [card_powersetCard, card_univ, Fintype.card_fin]
  apply le_trans (sum_le_sum (fun i _ => Nat.choose_le_choose i hn))
  apply sum_le_sum_of_subset
  intro i hi
  simp only [mem_filter, mem_range] at hi ⊢
  omega

private def packet (f : X → Y → Bool) (c : Fin n → Y) (d : ℕ) (s : ↥(packs n d)) :
    X → ℝ := fun x => ∏ i ∈ s.val, Paths.signed f x (c i)

private theorem packet_toggle (f : X → Y → Bool) (c : Fin n → Y) (d : ℕ)
    (s : ↥(packs n d)) (i : Fin n) :
    (fun x => Paths.signed f x (c i)) * packet f c d s ∈
      Submodule.span ℝ (Set.range (packet f c (d + 1))) := by
  apply Submodule.subset_span
  have hs := packs_mem.mp s.property
  by_cases hi : i ∈ s.val
  · have hcard := card_erase_add_one hi
    refine ⟨⟨s.val.erase i, packs_mem.mpr (by omega)⟩, ?_⟩
    ext x
    simp only [packet, Pi.mul_apply]
    rw [← mul_prod_erase s.val (fun a => Paths.signed f x (c a)) hi,
      ← mul_assoc, ← sq, Angle.sign_square, one_mul]
  · have hcard := card_insert_of_notMem hi
    refine ⟨⟨insert i s.val, packs_mem.mpr (by omega)⟩, ?_⟩
    ext x
    simp only [packet, Pi.mul_apply, prod_insert hi]

private theorem packet_contains (c : Fin n → Y)
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col)) (d : ℕ) :
    degree f d ≤ Submodule.span ℝ (Set.range (packet f c d)) := by
  induction d with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨∅, packs_mem.mpr (by simp)⟩, ?_⟩
    ext x
    simp [packet]
  | succ d ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    let u : X → ℝ := fun x => ∏ j : Fin d, Paths.signed f x (w j.succ)
    have hu : u ∈ degree f d := Submodule.subset_span ⟨fun j => w j.succ, rfl⟩
    have hw : (Paths.signed f).col (w 0) ∈
        Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) := by
      rw [hc]
      exact Submodule.subset_span (Set.mem_range_self _)
    have he : (fun x => ∏ j, Paths.signed f x (w j)) = u * (Paths.signed f).col (w 0) := by
      ext x
      rw [Fin.prod_univ_succ, Pi.mul_apply, mul_comm]
      rfl
    change (fun x => ∏ j, Paths.signed f x (w j)) ∈ Submodule.span ℝ (Set.range (packet f c (d + 1)))
    rw [he]
    apply mul_span hw
    intro i
    rw [mul_comm]
    apply mul_span (ih hu)
    intro s
    exact packet_toggle f c d s i

theorem degree_width [Fintype X] [Fintype Y] (hr : (commMatrix f).rank ≤ r) (d : ℕ) :
    Module.finrank ℝ (degree f d) ≤ count r d := by
  obtain ⟨c, _, hc⟩ := code_columns (Paths.signed f)
  have hn := (Paths.signed_rank f).trans (Nat.succ_le_succ hr)
  apply (Submodule.finrank_mono (packet_contains c hc d)).trans
  apply (finrank_range_le_card (R := ℝ) (packet f c d)).trans
  rw [Fintype.card_coe]
  exact packs_count hn d

private theorem columns_bound [Fintype X] [Fintype Y] (hr : (commMatrix f).rank ≤ r)
    {A : Matrix X X ℝ} (hA : ∀ j, A.col j ∈ degree f d) : A.rank ≤ count r d := by
  rw [← Matrix.finrank_span_range_col]
  apply le_trans _ (degree_width hr d)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact hA j

theorem shells_width [Fintype X] [Fintype Y] [Nonempty Y] {Z : Matrix X X ℝ}
    (hr : (commMatrix f).rank ≤ r)
    (hz : ∀ j, Z.col j ∈ Submodule.span ℝ (Set.range (fun y : Y => fun i => Paths.signed f i y)))
    (d : ℕ) :
    (shells Z (full X) d).1.rank ≤ count r d ∧
    (shells Z (full X) d).2.rank ≤ count r (d - 1) :=
  ⟨columns_bound hr (fun j => (shells_col hz d j).1),
    columns_bound hr (fun j => (shells_col hz d j).2)⟩

end LogRank.Halo
