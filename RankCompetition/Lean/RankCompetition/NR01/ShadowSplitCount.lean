module

public import RankCompetition.NR01.ShadowAsymmetric

/-!
# The number of singular vertices near an upper vertex bound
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

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {c : Fin r → ℝ}

def resolves (c : Fin r → ℝ) (x : Points W b) :=
  univ.filter fun y : Points W c => active y.val ⊆ active x.val

theorem resolves_unique {x z : Points W b} {y : Points W c}
    (hx : y ∈ resolves c x) (hz : y ∈ resolves c z) : x = z := by
  exact Subtype.ext (y.property.2.unique x.property.1.1 z.property.1.1 fun _ hi =>
    (mem_active.mp ((mem_filter.mp hx).2 hi)).trans
      (mem_active.mp ((mem_filter.mp hz).2 hi)).symm)

theorem resolves_size (hp : Preserves W b c) (hc : Generic W c)
    {k : ℕ} (hcov : ∀ S : Finset (Fin r), S.card ≤ k → ∃ y : Points W c, S ⊆ active y.val)
    (x : Points W b) (hx : x ∈ singular W b) : k+1 ≤ (resolves c x).card := by
  let G := resolves c x
  have hex (y : G) : ∃ i ∈ active x.val, i ∉ active y.val.val := by
    by_contra! h
    have hsub := (mem_filter.mp y.property).2
    have hEq : active x.val = active y.val.val := Subset.antisymm (fun i hi => h i hi) hsub
    apply (mem_filter.mp hx).2
    rw [hEq]
    exact hc.basis y.val.property
  choose missing hmi hmiss using hex
  let S := univ.image missing
  have hsize : S.card ≤ G.card := card_image_le.trans (by simp)
  have hS : S ⊆ active x.val := by
    intro i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    exact hmi y
  by_contra! h
  obtain ⟨y,hy⟩ := hcov S (hsize.trans (Nat.le_of_lt_succ h))
  obtain ⟨z,hz,hzx⟩ := hp.local_lift hc x.property y.property.1 hS hy
  let zz : G := ⟨z,mem_filter.mpr ⟨mem_univ _,hzx⟩⟩
  exact hmiss zz (hz (mem_image.mpr ⟨zz,mem_univ _,rfl⟩))

theorem split_count (hp : Preserves W b c) (hc : Generic W c) (hpos : ∀ i, 0 < c i)
    {k : ℕ} (hcov : ∀ S : Finset (Fin r), S.card ≤ k → ∃ y : Points W c, S ⊆ active y.val) :
    Fintype.card (Points W b) + k * (singular W b).card ≤ Fintype.card (Points W c) := by
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have disj : Set.PairwiseDisjoint (↑(univ : Finset (Points W b)) : Set (Points W b))
      (resolves c) := by
    intro x _ z _ ne
    exact disjoint_left.mpr fun _ hx hz => ne (resolves_unique hx hz)
  have hle := card_le_univ ((univ : Finset (Points W b)).biUnion (resolves c))
  rw [card_biUnion disj] at hle
  have lower (x : Points W b) (_ : x ∈ univ) :
      1 + k * (if x ∈ singular W b then 1 else 0) ≤ (resolves c x).card := by
    by_cases hx : x ∈ singular W b
    · simpa [hx,add_comm] using resolves_size hp hc hcov _ hx
    simp only [hx,↓reduceIte,mul_zero,add_zero]
    exact card_pos.mpr ⟨e x,mem_filter.mpr ⟨mem_univ _,he x⟩⟩
  have h := (sum_le_sum lower).trans hle
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ,← mul_sum,← card_filter] at h
  simpa using h

end RankCompetition.NR01.Odd.Cubic
