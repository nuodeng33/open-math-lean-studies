module

public import RankCompetition.NR01.ShadowPatchCap

/-!
# Counting generic vertices outside selected groups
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

def irregular (e : Fin n ↪ Points W b) := univ.filter fun i => e i ∈ singular W b

def unseen (c : Fin r → ℝ) (e : Fin n ↪ Points W b) (R : Finset (Fin n)) :=
  (R.biUnion fun i => resolves c (e i))ᶜ

theorem seen {e : Fin n ↪ Points W b} {R : Finset (Fin n)} {y : Points W c}
    (h : y ∉ unseen c e R) : ∃ i ∈ R, active y.val ⊆ active (e i).val := by
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp (not_not.mp (mt mem_compl.mpr h))
  exact ⟨i,hi,(mem_filter.mp hy).2⟩

theorem unseen_count (hp : Preserves W b c) (hc : Generic W c) (hpos : ∀ i, 0 < c i)
    {k : ℕ} (hcov : ∀ S : Finset (Fin r), S.card ≤ k → ∃ y : Points W c, S ⊆ active y.val)
    (e : Fin n ↪ Points W b) (R : Finset (Fin n)) :
    (unseen c e R).card + R.card + k * (R ∩ irregular e).card ≤ Fintype.card (Points W c) := by
  obtain ⟨g,hg⟩ := hp.embedding hc hpos
  let groups := fun i => resolves c (e i)
  have disj : Set.PairwiseDisjoint (↑R : Set (Fin n)) groups := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hx hz => ne (e.injective (resolves_unique hx hz))
  have lower (i : Fin n) (_ : i ∈ R) :
      1 + k * (if i ∈ irregular e then 1 else 0) ≤ (groups i).card := by
    by_cases hx : i ∈ irregular e
    · simpa [hx,add_comm,groups] using resolves_size hp hc hcov (e i) (mem_filter.mp hx).2
    simp only [hx,↓reduceIte,mul_zero,add_zero]
    exact card_pos.mpr ⟨g (e i),mem_filter.mpr ⟨mem_univ _,hg (e i)⟩⟩
  have h := sum_le_sum lower
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,← card_filter,← card_biUnion disj] at h
  rw [show R.filter (· ∈ irregular e) = R ∩ irregular e by ext; simp] at h
  change (R.biUnion groups)ᶜ.card + R.card + _ ≤ _
  rw [card_compl]
  have := card_le_univ (R.biUnion groups)
  omega

theorem unseen_pair (hp : Preserves W b c) (hc : Generic W c) (hpos : ∀ i, 0 < c i)
    (hm : Fintype.card (Points W c) ≤ n+4) (hpair : PairCover W c)
    (htrip : n+4 ≤ Fintype.card (Points W c) → num W c 3 = r.choose 3)
    (hr : 3 ≤ r) (e : Fin n ↪ Points W b) :
    (irregular e).card ≤ 1 ∧
    (unseen c e univ).card ≤ 4-3*(irregular e).card ∧
    (unseen c e (irregular e)ᶜ).card ≤ 4+(irregular e).card := by
  have hu := unseen_count hp hc hpos (k := 2) hpair e univ
  rw [card_univ,Fintype.card_fin,univ_inter] at hu
  have ht := unseen_count hp hc hpos (k := 2) hpair e (irregular e)ᶜ
  rw [card_compl,Fintype.card_fin] at ht
  refine ⟨?_,?_,by omega⟩ <;> by_cases h : n+4 ≤ Fintype.card (Points W c)
  all_goals try omega
  all_goals
    have hc3 : ∀ S : Finset (Fin r), S.card ≤ 3 → ∃ y : Points W c, S ⊆ active y.val :=
      fun _ hs => faces_cover (k := 3) (by rw [Fintype.card_fin];exact hr)
        (by rw [Fintype.card_fin,htrip h]) hs
    have h' := unseen_count hp hc hpos hc3 e univ
    rw [card_univ,Fintype.card_fin,univ_inter] at h'
    omega

end RankCompetition.NR01.Odd.Cubic
