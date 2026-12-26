module

public import RankCompetition.NR01.TransferLocal
public import RankCompetition.NR01.TransferSimplex

/-! If a lifted vertex and its neighbors project to the unit
circle then every coordinate reset toward it preserves unit projections.
The proof works with no restriction on the amplitudes in a block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice Quadratic

variable {n r : ℕ} [NeZero n] {p : Pair n r}
  {S : Finset (Finset (Fin r))} {x y z : LiftVertices p}

lemma opening_ne {i : act p x} : opening p x y i ≠ 0 ↔ i.val ∉ act p y :=
  not_congr (mem_active (x := y.val) (i := i.val)).symm

namespace SimplexBlocks

variable (hs : SimplexBlocks p S)

include hs

lemma complementary (x : LiftVertices p) : Complementary p x := by
  intro i
  obtain ⟨D,hd,hi⟩ := hs.block i.val
  obtain ⟨k,hk,hk'⟩ := hs.missing x hd
  have hne : k ≠ i.val := fun e => hk' (e.symm ▸ i.property)
  refine ⟨k,fun he => hk' (mem_active.mpr he),?_⟩
  intro z hz
  exact mem_active.mp (hs.other_active z hd hi (opening_ne.mp hz) hk hne)

lemma single (x : LiftVertices p) (i : act p x) : ∃ y, act p x \ act p y = {i.val} := by
  obtain ⟨D,hd,hi⟩ := hs.block i.val
  obtain ⟨z,hz⟩ := hs.change x hd hi
  have he : i.val ∉ act p z := by
    intro hi'
    obtain ⟨j,hj,hj'⟩ := hs.missing z hd
    by_cases hji : j = i.val
    · exact hj' (hji.symm ▸ hi')
    exact hj' (hz (mem_union_right _ (mem_erase.mpr ⟨hji,hj⟩)))
  refine ⟨z,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨i.property,he⟩))⟩
  intro k hk
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  apply mem_singleton.mpr
  by_contra hne
  by_cases hD : k ∈ D
  · exact hk' (hz (mem_union_right _ (mem_erase.mpr ⟨hne,hD⟩)))
  exact hk' (hz (mem_union_left _ (mem_sdiff.mpr ⟨hk,hD⟩)))

lemma witnesses (hu : UnitStar p x) :
    Witnesses (opening p x) (fun z => 2 * deficit p z) := by
  constructor
  · intro i
    obtain ⟨z,hz⟩ := hs.single x i
    have he : (act p x \ act p z).card ≤ 1 := by simp [hz]
    have hi : i.val ∈ act p x \ act p z := by simp [hz]
    refine ⟨z,by dsimp only; rw [hu z he,mul_zero], opening_ne.mpr (mem_sdiff.mp hi).2,?_⟩
    intro k hne
    by_contra hk
    have ht : k.val ∈ act p x \ act p z := mem_sdiff.mpr ⟨k.property,opening_ne.mp hk⟩
    rw [hz,mem_singleton] at ht
    exact hne (Subtype.ext ht)
  intro y i j hi hj _
  obtain ⟨D,hd,hD⟩ := hs.block i.val
  obtain ⟨E,he,hE⟩ := hs.block j.val
  obtain ⟨z,hz⟩ := hs.mix x y hd he
  have ha (k : act p x) (hk : k.val ∈ D ∪ E) (ho : opening p x y k ≠ 0) :
      opening p x z k ≠ 0 := by
    apply opening_ne.mpr
    rw [hz]
    intro hm
    exact (mem_union.mp hm).elim (fun h => (mem_sdiff.mp h).2 hk)
      (fun h => opening_ne.mp ho (mem_inter.mp h).1)
  refine ⟨z,ha i (mem_union_left _ hD) hi,ha j (mem_union_right _ hE) hj,?_⟩
  intro k hki hkj
  apply (mem_active (x := z.val) (i := k.val)).mp
  change k.val ∈ act p z
  rw [hz]
  by_cases hU : k.val ∈ D ∪ E
  · refine mem_union_right _ (mem_inter.mpr ⟨?_,hU⟩)
    rcases mem_union.mp hU with hk|hk
    · exact hs.other_active y hd hD (opening_ne.mp hi) hk (fun e => hki (Subtype.ext e))
    exact hs.other_active y he hE (opening_ne.mp hj) hk (fun e => hkj (Subtype.ext e))
  exact mem_union_left _ (mem_sdiff.mpr ⟨k.property,hU⟩)

theorem hereditary (hn : 3 ≤ n) (hu : UnitStar p x)
    (hy : deficit p y = 0) (hz : act p x \ act p z ⊆ act p x \ act p y) :
    deficit p z = 0 :=
  reset_unit hn (hs.complementary x) hu (hs.witnesses hu) hy hz

end SimplexBlocks
end RankCompetition.NR01.Transfer
