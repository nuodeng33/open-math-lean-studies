module

public import RankCompetition.NR01.ShadowDirectedPair

/-!
# Parallel terminal pairs in a block
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {e f : Fin n}

theorem side_can_only (g : F.Gate U t a b) (g' : F.Gate U t e f)
    (he : F.boundary U e) : e = a ∨ e = b := by
  apply sides_only F.size g.diff
  rcases he with ⟨he,_⟩|⟨he,_⟩
  · rw [← step e]
    exact F.push_det g (F.push_side g' he (Or.inl rfl) (Or.inr rfl) (cyclic_step F.size _).1)
  have h := F.push_det g (F.push_side g' he (Or.inr rfl)
    (Or.inl rfl) (cyclic_step F.size _).1.symm)
  rw [step] at h
  unfold chordDet at *
  linear_combination h

omit [NeZero n] in
theorem opposite_label (g : F.Gate U t a b) (g' : F.Gate U s e f)
    (ho : root a + root b = 0) (hp : root e + root f = 0)
    (hi : i ∈ F.block U) : t = s := by
  obtain ⟨j,hj⟩ := F.push_exists g hi
  obtain ⟨c,_,he,hlt⟩ := F.same_ratio g hj
  have hsum : slack n e j + slack n f j = c * slack n e i + c * slack n f i := by
    rw [← mul_add,← sum_equal ho hp,← sum_equal ho hp,he a g.left,he b g.right,mul_add]
  have hweak (x : Fin n) (hx : F.B x ⊆ U) : c * slack n x i ≤ slack n x j := by
    by_cases hn : t ∈ F.B x
    · exact (hlt x hx hn).le
    exact (he x (fun _ h => mem_erase.mpr ⟨fun e => hn (e ▸ h),hx h⟩)).ge
  have hu := g'.left.trans (erase_subset s _)
  have hv := g'.right.trans (erase_subset s _)
  by_contra hn
  have hm : t ∈ F.B e ∪ F.B f := by rw [g'.rows]; exact mem_erase.mpr ⟨hn,g.member⟩
  rcases mem_union.mp hm with hm|hm
  · exact (add_lt_add_of_lt_of_le (hlt e hu hm) (hweak f hv)).ne hsum.symm
  exact (add_lt_add_of_le_of_lt (hweak e hu) (hlt f hv hm)).ne hsum.symm

theorem meets (ha : F.boundary U a) : ∃ i ∈ F.block U, incidentAt a i := by
  rcases ha with ⟨h,_⟩|⟨h,_⟩
  · exact ⟨_,h,Or.inl rfl⟩
  exact ⟨_,h,Or.inr rfl⟩

theorem parallel_same (g : F.Gate U t a b) (ho : root a + root b = 0)
    (g' : F.Gate U s e f) (hp : root e + root f = 0)
    (he : F.boundary U e) : e = a ∨ e = b := by
  obtain ⟨_,hi,_⟩ := F.meets he
  have ht := F.opposite_label g g' ho hp hi
  subst s
  exact F.side_can_only g g' he

end Joint

end RankCompetition.NR01.Odd.Cubic
