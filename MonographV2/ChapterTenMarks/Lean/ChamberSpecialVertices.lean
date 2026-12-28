import ChamberSliceCounts

/-! Two incident triples on four labels determine exactly four wall indices. -/
namespace Chapter10.WeakJacobian.Paper.Pert
open Finset ChamberCombinatorics Perturbed.Chamber
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem labels3_card (t : Fin 35) : (labels3 t).card = 3 := by
  obtain ⟨a,b⟩ := sorted_labels t
  exact card_eq_three.mpr ⟨_,_,_,a.ne,(a.trans b).ne,b.ne,rfl⟩

def activeWalls {Y : Type*} (H : Fin 35 → Y → ℝ) (y : Y) : Finset (Fin 35) :=
  univ.filter (fun t => H t y = 0)

theorem special_vertex4 {W Y : Type*} [DecidableEq W] (p : Finset (Fin 7) → W)
    (H : Fin 35 → Y → ℝ) (y : Y)
    (hcl : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (hh : ∀ t, H t y = 0 ↔ activeTriple p (labels3 t))
    (hwalls : ∀ a b c, activeTriple p a → activeTriple p b → activeTriple p c →
      a ≠ b → a ≠ c → b ≠ c → (a ∪ b ∪ c).card ≤ 4)
    (a b : Fin 35) (ab : a ≠ b) (ha : H a y = 0) (hb : H b y = 0)
    (small : (labels3 a ∪ labels3 b).card ≤ 4) : (activeWalls H y).card = 4 := by
  have h₁ := (hh a).mp ha
  have h₂ := (hh b).mp hb
  have hne : labels3 a ≠ labels3 b := fun e => ab (tripleLabel_inj e)
  let q := labels3 a ∪ labels3 b
  have hq : q.card = 4 := by
    change q.card ≤ 4 at small
    by_contra h
    have eq₁ : labels3 a = q := eq_of_subset_of_card_le subset_union_left (by
      have he := h₁.1
      omega)
    have eq₂ : labels3 b = q := eq_of_subset_of_card_le subset_union_right (by
      have he := h₂.1
      omega)
    exact hne (eq₁.trans eq₂.symm)
  obtain ⟨u,hu,ua⟩ := h₁.2
  obtain ⟨v,hv,vb⟩ := h₂.2
  have uv : u = v := by
    by_contra h
    have m := (card_le_card (inter_subset_inter ua vb)).trans
      (different_space_labels p hcl u v hu hv h)
    have e := card_union_add_card_inter (labels3 a) (labels3 b)
    rw [h₁.1,h₂.1] at e
    change (labels3 a ∪ labels3 b).card = 4 at hq
    omega
  subst v
  have inside : q ⊆ labels p u := union_subset ua vb
  have eq : (activeWalls H y).image labels3 = q.powersetCard 3 := by
    ext t
    rw [mem_image,mem_powersetCard]
    constructor
    · rintro ⟨c,hc,rfl⟩
      have ac := (hh c).mp (mem_filter.mp hc).2
      refine ⟨?_,ac.1⟩
      by_cases h : labels3 a = labels3 c
      · rw [← h]
        exact subset_union_left
      by_cases k : labels3 b = labels3 c
      · rw [← k]
        exact subset_union_right
      have bound : (q ∪ labels3 c).card ≤ 4 :=
        hwalls _ _ _ h₁ h₂ ac hne h k
      have same : q = q ∪ labels3 c :=
        eq_of_subset_of_card_le subset_union_left (bound.trans hq.ge)
      exact (show labels3 c ⊆ q ∪ labels3 c from subset_union_right).trans same.ge
    · rintro ⟨ht,tc⟩
      obtain ⟨c,rfl⟩ := tripleLabel_cover t tc
      exact ⟨c,mem_filter.mpr ⟨mem_univ _,(hh c).mpr ⟨tc,u,hu,ht.trans inside⟩⟩,rfl⟩
  rw [← card_image_of_injective _ tripleLabel_inj,eq,card_powersetCard,hq]
  decide +kernel

#print axioms special_vertex4
end
end Chapter10.WeakJacobian.Paper.Pert
