module

public import RankCompetition.NR01.ShadowTransition

/-!
# At most one center lies away from the two terminal rows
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

variable {U : Finset (Fin r)} {z : Fin n}

theorem away_axis (hc : Nat.Coprime 3 n) (g : F.Gate U t a b)
    (ho : root a + root b ≠ 0) (hi : i ∈ F.block U)
    (ha : ¬ incidentAt a i) (hb : ¬ incidentAt b i) :
    (root i)^2 = spin n * root a * root b ∧
      ∃ j ∉ F.block U, root i + root j = 0 := by
  obtain ⟨j,hj⟩ := F.push_exists g hi
  have h1 : a ≠ b+1 := fun e => F.gate_disjoint g (Or.inl rfl) (Or.inr e)
  have h2 : b ≠ a+1 := fun e => F.gate_disjoint g (Or.inr e) (Or.inl rfl)
  obtain ⟨he,hq⟩ := axial F.size hc g.diff h1 h2 ho ha hb (F.push_det g hj)
  exact ⟨hq,j,F.push_away g hj,he⟩

theorem unique_middle (hc : Nat.Coprime 3 n) (g : F.Gate U t a b)
    (ho : root a + root b ≠ 0)
    (hi : i ∈ F.block U) (hai : ¬incidentAt a i) (hbi : ¬incidentAt b i)
    (hj : j ∈ F.block U) (haj : ¬incidentAt a j) (hbj : ¬incidentAt b j) :
    i = j := by
  obtain ⟨h1,k,hk,e⟩ := F.away_axis hc g ho hi hai hbi
  have h2 := (F.away_axis hc g ho hj haj hbj).1
  have he : (root i - root j) * (root i + root j) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp he with he|he
  · exact root_inj n (sub_eq_zero.mp he)
  have he' := root_inj n (show root j = root k by linear_combination he - e)
  exact (hk (he' ▸ hj)).elim

structure Triple (U : Finset (Fin r)) (a b i j z : Fin n) : Prop where
  first : incidentAt a i
  second : incidentAt b j
  sep : i ≠ j
  left : i ≠ z
  right : j ≠ z
  covers : F.block U = {i,j,z}
  midpoint : (root z)^2 = root i * root j

theorem fix_middle (hc : Nat.Coprime 3 n) (g : F.Gate U t a b)
    (ho : root a + root b ≠ 0)
    (hi : i ∈ F.block U) (hai : incidentAt a i)
    (hj : j ∈ F.block U) (hbj : incidentAt b j)
    (hz : z ∈ F.block U) (haz : ¬incidentAt a z) (hbz : ¬incidentAt b z) :
    F.Triple U a b i j z := by
  have hij : i ≠ j := fun e => F.gate_disjoint g hai (e.symm ▸ hbj)
  have hiz : i ≠ z := fun e => haz (e ▸ hai)
  have hjz : j ≠ z := fun e => hbz (e ▸ hbj)
  refine ⟨hai,hbj,hij,hiz,hjz,?_,?_⟩
  · refine Subset.antisymm ?_ (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hz)))
    intro s hs
    by_cases h : incidentAt a s
    · exact mem_insert.mpr (Or.inl (F.contact_unique g hs hi h hai))
    apply mem_insert_of_mem
    by_cases h' : incidentAt b s
    · exact mem_insert.mpr (Or.inl (F.contact_unique g.swap hs hj h' hbj))
    exact mem_insert_of_mem (mem_singleton.mpr (F.unique_middle hc g ho hs h h' hz haz hbz))
  exact (F.away_axis hc g ho hz haz hbz).1.trans (F.oriented g hi hj hai hbj).symm

theorem triple (hc : Nat.Coprime 3 n) (g : F.Gate U t a b)
    (ho : root a + root b ≠ 0) (ha : F.boundary U a) (hcard : 3 ≤ (F.block U).card) :
    ∃ i j z, F.Triple U a b i j z := by
  obtain ⟨i,hi,hai⟩ := F.meets ha
  obtain ⟨j,hj,z,hz,hjz⟩ := one_lt_card.mp (show 1 < ((F.block U).erase i).card by
    have := card_erase_add_one hi;omega)
  obtain ⟨hji,hj'⟩ := mem_erase.mp hj
  obtain ⟨hzi,hz'⟩ := mem_erase.mp hz
  have haj : ¬ incidentAt a j := fun e => hji (F.contact_unique g hj' hi e hai)
  have haz : ¬ incidentAt a z := fun e => hzi (F.contact_unique g hz' hi e hai)
  by_cases hbj : incidentAt b j
  · have hbz : ¬ incidentAt b z := fun e => hjz (F.contact_unique g.swap hj' hz' hbj e)
    exact ⟨_,_,_,F.fix_middle hc g ho hi hai hj' hbj hz' haz hbz⟩
  have hbz : incidentAt b z := Classical.byContradiction fun e =>
    hjz (F.unique_middle hc g ho hj' haj hbj hz' haz e)
  exact ⟨_,_,_,F.fix_middle hc g ho hi hai hz' hbz hj' haj hbj⟩

theorem middle_product (h : F.Triple U a b i j z) :
    ∏ r ∈ F.block U, root r = (root z)^3 := by
  rw [h.covers,prod_insert (by simp [h.sep,h.left]),prod_insert (by simp [h.right]),
    prod_singleton,← mul_assoc,← h.midpoint]
  ring

theorem middle_forbidden (hc : Nat.Coprime 3 n) (h : F.Triple U a b i j z)
    {e f : Fin n} (he : F.boundary U e) (hez : incidentAt e z) (g : F.Gate U t e f) :
    root e + root f = 0 := by
  by_contra hn
  have hcard : 3 ≤ (F.block U).card := by
    rw [h.covers]
    exact (card_eq_three.mpr ⟨i,j,z,h.sep,h.left,h.right,rfl⟩).ge
  obtain ⟨u,v,w,h'⟩ := F.triple hc g hn he hcard
  have he' := unit_cube_inj hc (is_root z) (is_root w)
    ((F.middle_product h).symm.trans (F.middle_product h'))
  have hzw := root_inj n he'
  subst w
  have hu : u ∈ F.block U := by rw [h'.covers]; simp
  have hz : z ∈ F.block U := by rw [h'.covers]; simp
  exact h'.left (F.contact_unique g hu hz h'.first hez)

end Joint

end RankCompetition.NR01.Odd.Cubic
