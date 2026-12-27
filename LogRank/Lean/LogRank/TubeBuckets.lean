module

public import LogRank.TubeBucketsBase
import Mathlib.Data.Fintype.Powerset

/-! Many rows share a set of exceptional coordinate buckets. On all
other buckets the energy bound holds simultaneously for all retained
rows, so the local rank estimates can be combined. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X : Type} [Fintype X] {r b p A L : ℕ}

namespace Tube

/-- Partition all coordinates and retain one class of rows with a
common exceptional set. Empty row and column domains are allowed. -/
theorem class_partition (E : Matrix X (Fin r) ℝ)
    (hA : 0 < A) (hL : 0 < L) (h : ∀ x, ∑ i, (E x i)^2 ≤ (b : ℝ)) :
    ∃ (U : Finset X) (c : Fin r → Fin L) (B : Finset (Fin L)),
      Fintype.card X ≤ 2^L*U.card ∧ B.card ≤ A*b ∧
      (∀ i, (Finset.univ.filter (fun y => c y = i)).card ≤ r/L+1) ∧
      ∀ i ∉ B, ∀ x ∈ U,
        ∑ y ∈ Finset.univ.filter (fun y => c y = i), (E x y)^2 ≤ 1 / (A : ℝ) := by
  obtain ⟨c,hc⟩ := split r hL
  let bad (x : X) := Finset.univ.filter (fun i =>
    1 / (A : ℝ) < ∑ y ∈ Finset.univ.filter (fun y => c y = i), (E x y)^2)
  obtain ⟨B,hB⟩ := Sparse.large_class Finset.univ bad
  rw [Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at hB
  let U := Finset.univ.filter fun x => bad x = B
  by_cases hU : U.Nonempty
  · obtain ⟨x,hx⟩ := hU
    have he : bad x = B := (Finset.mem_filter.mp hx).2
    refine ⟨U,c,B,hB,he ▸ bad_count (E x) hA (h x) c,hc,?_⟩
    intro i hi z hz
    apply le_of_not_gt
    intro hn
    apply hi
    rw [← (Finset.mem_filter.mp hz).2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  exact ⟨U,c,∅,hB,Nat.zero_le _,hc,fun _ _ x hx => (hU ⟨x,hx⟩).elim⟩

end Tube

/-- A local rank bound p at energy threshold 1/A gives a global
rank bound on a row class of relative density at least 2^(-L). -/
theorem tube_partition_general (M E : Matrix X (Fin r) ℝ)
    (hA : 0 < A) (hL : 0 < L) (h : ∀ x, ∑ i, (E x i)^2 ≤ (b : ℝ))
    (hc : ∀ (U : Finset X) (J : Finset (Fin r)),
      (∀ x ∈ U, ∑ i ∈ J, (E x i)^2 ≤ 1 / (A : ℝ)) →
        (M.submatrix (Subtype.val : ↥U → X) (Subtype.val : ↥J → Fin r)).rank ≤ p) :
    ∃ U : Finset X, Fintype.card X ≤ 2^L*U.card ∧
      (M.submatrix (Subtype.val : ↥U → X) id).rank ≤ L*p+A*b*(r/L+1) := by
  obtain ⟨U,c,B,hU,hB,hs,he⟩ := Tube.class_partition E hA hL h
  let J (i : Fin L) := Finset.univ.filter (fun y => c y = i)
  have hcover (y : Fin r) : ∃ i, y ∈ J i :=
    ⟨c y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  refine ⟨U,hU,?_⟩
  have ht := Tube.rank_glue (M.submatrix (Subtype.val : ↥U → X) id) J B hcover hs
    (p := p) (fun i hi => hc U (J i) (he i hi))
  exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _)

/-- Use 256b buckets and local squared error at most 1/16. -/
theorem tube_partition (M E : Matrix X (Fin r) ℝ) (hb : 0 < b)
    (h : ∀ x, ∑ i, (E x i)^2 ≤ (b : ℝ))
    (hc : ∀ (U : Finset X) (J : Finset (Fin r)),
      (∀ x ∈ U, ∑ i ∈ J, (E x i)^2 ≤ 1/16) →
        (M.submatrix (Subtype.val : ↥U → X) (Subtype.val : ↥J → Fin r)).rank ≤ p) :
    ∃ U : Finset X, Fintype.card X ≤ 2^(256*b)*U.card ∧
      (M.submatrix (Subtype.val : ↥U → X) id).rank ≤ 256*b*p+16*b*(r/(256*b)+1) := by
  apply tube_partition_general M E (A := 16) (L := 256*b) (by decide)
    (Nat.mul_pos (by decide) hb) h
  intro U J he
  apply hc U J
  simpa only [Nat.cast_ofNat] using he

end LogRank
