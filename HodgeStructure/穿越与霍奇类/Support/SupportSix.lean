import SupportBounds

/-!
The six coordinates in lexicographic order correspond to the pairs
01, 02, 03, 12, 13, 23. The checks below use kernel reduction.
-/
open StructureCompetition Set Filter Topology Module
noncomputable section
namespace SupportChoice
abbrev Edge := Fin 6

def vertices : Edge → Finset (Fin 4) := ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]

def touched (s : Finset Edge) := (s.biUnion vertices).card

def lowerFaces : Fin 7 → Finset Edge :=
  ![{0,5}, {1,4}, {2,3}, {0,1,3}, {0,2,4}, {1,2,5}, {3,4,5}]

def upperFaces : Fin 20 → Finset Edge :=
  ![{0,1,2}, {3,4,5}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3}, {0,2,4}, {0,2,5}, {0,3,4}, {0,3,5},
    {0,4,5}, {1,2,3}, {1,2,4}, {1,2,5}, {1,3,4}, {1,3,5}, {1,4,5}, {2,3,4}, {2,3,5}, {2,4,5}]

def outside (s : Finset Edge) := (Finset.univ.filter fun i => i ∉ s).card

theorem lower_missing : ∀ a b, ∃ i, i ∉ lowerFaces a ∧ i ∉ lowerFaces b := by
  decide +kernel

theorem lower_counts : ∀ a, 3 ≤ outside (lowerFaces a) := by decide +kernel
theorem upper_counts : ∀ a, 3 ≤ outside (upperFaces a) := by decide +kernel

theorem classify_low : ∀ s : Finset Edge,
    s.card ≤ 2 ∨ (s.card = 3 ∧ touched s ≤ 3) ↔ ∃ a, s ⊆ lowerFaces a := by
  decide +kernel

theorem classify_high : ∀ s : Finset Edge,
    s.card ≤ 3 ↔ ∃ a, s ⊆ upperFaces a := by
  decide +kernel

theorem touched_high : ∀ s : Finset Edge, 4 ≤ s.card → 4 ≤ touched s := by
  decide +kernel

theorem lower_gap : ∀ T : Finset (Fin 7), T.card < 3 →
    ∃ i : Edge, ∀ a ∈ T, i ∉ lowerFaces a := by
  decide +kernel

theorem upper_gap (T : Finset (Fin 20)) (ht : T.Nonempty) (hj : T.card ≤ 1) :
    ∃ i : Edge, ∀ a ∈ T, i ∉ upperFaces a := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (upper_counts a))
  refine ⟨i,fun b hb => ?_⟩
  rw [Finset.card_le_one.mp hj b hb a ha]
  exact (Finset.mem_filter.mp hi).2

def price (s : Finset Edge) (n : ℕ) :=
  if s = ∅ then 0 else 1 + touched s * n + s.card * n^2

theorem price_low (s : Finset Edge) {n : ℕ} (hn : 1 ≤ n) :
    price s n ≤ 1 + 3*n + 3*n^2 ↔ ∃ a, s ⊆ lowerFaces a := by
  rw [← classify_low]
  have hv : touched s ≤ 4 := Finset.card_le_univ _
  unfold price
  split
  · next h => rw [h]; simp
  · constructor
    · intro h
      by_cases h2 : s.card ≤ 2
      · exact Or.inl h2
      right
      have h3 : s.card ≤ 3 := by
        by_contra! h4
        have h5 := touched_high s h4
        nlinarith [Nat.mul_le_mul_right (n^2) h4,Nat.mul_le_mul_right n h5]
      refine ⟨by omega,?_⟩
      nlinarith [Nat.mul_le_mul_right (n^2) (show 3 ≤ s.card by omega)]
    · rintro (h|⟨h,hb⟩)
      · nlinarith [Nat.mul_le_mul_right (n^2) h,Nat.mul_le_mul_right n hv]
      · rw [h]; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _) _

theorem price_high (s : Finset Edge) {n : ℕ} (hn : 1 ≤ n) :
    price s n ≤ 1 + 4*n + 3*n^2 ↔ ∃ a, s ⊆ upperFaces a := by
  rw [← classify_high]
  have hv : touched s ≤ 4 := Finset.card_le_univ _
  unfold price
  split
  · next h => rw [h]; simp
  · constructor
    · intro h
      by_contra! h4
      have h5 := touched_high s h4
      nlinarith [Nat.mul_le_mul_right (n^2) h4,Nat.mul_le_mul_right n h5]
    · intro h
      nlinarith [Nat.mul_le_mul_right (n^2) h,Nat.mul_le_mul_right n hv]

def low (j : ℕ) : ℝ :=
  if j < 3 then 1 else if j = 3 then Real.sqrt (2/3) else Real.sqrt (1/2)

def high (j : ℕ) : ℝ :=
  if j = 1 then 1 else Real.sqrt (1/2)

theorem score_low {j : ℕ} (hj : 1 ≤ j) : faceScore lowerFaces j = low j := by
  unfold low
  split_ifs with h h3
  · exact no_cover _ hj (fun T _ ht => lower_gap T (by omega))
  · subst j
    apply le_antisymm
    · let T : Finset (Fin 7) := {0,1,2}
      have hc : T.card = 3 := by decide +kernel
      have hm : ∀ i, missCount lowerFaces T i = 2 := by decide +kernel
      refine score_upper _ T (by decide +kernel) hc.le fun i => ?_
      rw [hm,hc]
      norm_num
    · have he := first_cover lowerFaces (by decide : 1 ≤ 3) lower_gap
      norm_num at he ⊢
      exact he
  · apply le_antisymm
    · let T : Finset (Fin 7) := {3,4,5,6}
      have hc : T.card = 4 := by decide +kernel
      have hm : ∀ i, missCount lowerFaces T i = 2 := by decide +kernel
      refine score_upper _ T (by decide +kernel) (by omega) fun i => ?_
      rw [hm,hc]
      norm_num
    · refine uniform_lower _ hj fun a => ?_
      change 1 / 2 * (Fintype.card (Fin 6) : ℝ) ≤ (outside (lowerFaces a) : ℝ)
      rw [Fintype.card_fin]
      have ha : (3:ℝ) ≤ outside (lowerFaces a) := by exact_mod_cast lower_counts a
      linarith

theorem score_high {j : ℕ} (hj : 1 ≤ j) : faceScore upperFaces j = high j := by
  unfold high
  split_ifs with h
  · subst j
    exact no_cover _ (by decide) upper_gap
  · apply le_antisymm
    · let T : Finset (Fin 20) := {0,1}
      have hc : T.card = 2 := by decide +kernel
      have hm : ∀ i, missCount upperFaces T i = 1 := by decide +kernel
      refine score_upper _ T (by decide +kernel) (by omega) fun i => ?_
      rw [hm,hc]
      norm_num
    · refine uniform_lower _ hj fun a => ?_
      change 1 / 2 * (Fintype.card (Fin 6) : ℝ) ≤ (outside (upperFaces a) : ℝ)
      rw [Fintype.card_fin]
      have ha : (3:ℝ) ≤ outside (upperFaces a) := by exact_mod_cast upper_counts a
      linarith

end SupportChoice
