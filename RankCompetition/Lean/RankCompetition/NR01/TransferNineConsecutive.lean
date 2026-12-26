module

public import RankCompetition.NR01.TransferNineParallel

/-! A normalized marked simplex consists of consecutive
polygon vertices. Each exit direction constrains the order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : NineSlice W b)
  {i j k l : I}

theorem nine_same_simplex (hi : i ∈ P.L) (hk : k ∈ active (P.v i).val) (hl : k ∈ P.L) :
    F.next (P.v i) k = P.v k := by
  apply F.unique hk
  · rw [P.act k hl]
    exact notMem_erase _ _
  intro j hj hne
  rw [P.act i hi] at hj
  rw [P.act k hl]
  exact mem_erase.mpr ⟨hne,(mem_erase.mp hj).2⟩

include F in
theorem nine_points_inward (hn : 0 < n) (hc : Circular M) (hm : P.Marked M) (hu : P.Normalized)
    (hi : i ∈ P.L) (he : P.EndLabel M i) (hj : j ∈ P.L) :
    Gon.score (M.proj (P.v j).val) (Gon.spin n * M.proj (P.v i).val) <
      Gon.score (M.proj (P.v j).val) (M.proj (P.v i).val) := by
  obtain ⟨w,_,⟨k,hk,hkw,hkeep⟩,hproj⟩ := hc _ (hm _ hi).1
  have hw : F.next (P.v i) k = w := F.unique hk hkw hkeep
  rw [← hw] at hproj
  have hkt : k ∈ P.T := by
    have hku : k ∈ P.U := by
      rw [P.act i hi] at hk
      exact (mem_erase.mp hk).2
    apply mem_sdiff.mpr
    refine ⟨hku,?_⟩
    intro hl
    rw [P.nine_same_simplex F hi hk hl] at hproj
    exact he k hl hproj
  obtain ⟨t,ht,hp⟩ := P.nine_parallel M F hu hi hj hkt
  have hl := F.linked (P.trans_active hj hkt)
  have m1 := (hm _ hj).1
  have m2 := (hm _ hj).2 _ hl
  have hne := show M.proj (P.v j).val ≠ M.proj (F.next (P.v j) k).val from
    fun h => hl.ne (M.inj _ m1 _ m2 h)
  rw [hproj] at hp
  exact Gon.inward hn (M.root _ m1) (M.root _ m2) hne ht hp

include F in
theorem nine_consecutive (hn : 29 ≤ n) (hc : Circular M) (hm : P.Marked M) (hu : P.Normalized) :
    P.Consecutive M := by
  have hle := card_le_card P.subset
  rw [P.big,F.full.dim] at hle
  have hsize : P.L.card < n := by omega
  have h0 : 0 < n := by omega
  intro f hf i hi j hj
  obtain ⟨l,hl,el,pl⟩ := P.end_label M hsize hm f hf hi
  obtain ⟨m,hm',em,pm⟩ := P.end_label M hsize hm f hf hj
  by_cases e : l = m
  · exact el.symm.trans ((congrArg f e).trans em)
  rcases Gon.choose_nearer h0 (M.root _ (hm _ hl).1) (M.root _ (hm _ hm').1)
      (P.projected_ne M hm hl hm' e) with h|h
  · exact ((P.nine_points_inward M F h0 hc hm hu hl pl hm').not_ge h).elim
  exact ((P.nine_points_inward M F h0 hc hm hu hm' pm hl).not_ge h).elim

end Packet

end RankCompetition.NR01.Odd.Slice
