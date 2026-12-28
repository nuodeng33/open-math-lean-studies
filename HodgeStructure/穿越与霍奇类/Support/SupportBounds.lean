import SupportDistance

/-! Uniform probability on test coordinates and on private coordinates.
These elementary certificates apply to arbitrary finite set systems.
-/
open StructureCompetition Set Filter Topology Module
noncomputable section
namespace SupportChoice
variable {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty A]
variable (M : A → Finset I)

def pointMass (k : I) (i : I) : ℝ := if i = k then 1 else 0

omit [Nonempty I] in
theorem miss_point (s : Finset I) {k : I} (h : k ∉ s) :
    miss s (pointMass k) = 1 := by
  unfold miss
  rw [Finset.sum_eq_single k]
  · simp [pointMass, h]
  · intro b _ hb
    simp [pointMass, hb]
  · simp

omit [Nonempty I] [Nonempty A] in
theorem point_bad (T : Finset A) (hun : ∃ k, ∀ a ∈ T, k ∉ M a) (r : ℝ)
    (hr : r ≤ 1) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ a ∈ T, r ≤ miss (M a) p := by
  obtain ⟨k,hk⟩ := hun
  refine ⟨pointMass k,fun i => ?_,?_,fun a ha => ?_⟩
  · unfold pointMass
    split <;> norm_num
  · simp [pointMass]
  · exact hr.trans (miss_point (M a) (hk a ha)).ge

theorem no_cover {j : ℕ} (hj : 1 ≤ j)
    (gap : ∀ T : Finset A, T.Nonempty → T.card ≤ j → ∃ k, ∀ a ∈ T, k ∉ M a) :
    faceScore M j = 1 := by
  classical
  apply le_antisymm
  · let a := Classical.arbitrary A
    rw [← Real.sqrt_one]
    refine score_upper M {a} (Finset.singleton_nonempty _) (by simpa using hj) ?_
    intro i
    rw [mul_one]
    exact_mod_cast (Finset.card_filter_le {a} (fun a => i ∉ M a))
  · rw [← Real.sqrt_one]
    exact score_lower M hj (fun T hT hl => point_bad M T (gap T hT hl) 1 le_rfl)

theorem uniform_lower {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (cost : ∀ a, r * Fintype.card I ≤ (Finset.univ.filter fun i => i ∉ M a).card) :
    Real.sqrt r ≤ faceScore M j := by
  apply score_lower _ hj
  intro T _ _
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => (Fintype.card I : ℝ)⁻¹,fun _ => by positivity,?_,?_⟩
  · simp [hn.ne']
  · intro a _
    refine ((le_div_iff₀ hn).mpr (cost a)).trans_eq ?_
    rw [div_eq_mul_inv,← Finset.sum_boole,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ M a <;> simp [h]

/-- If fewer than j choices always miss a direction then even j choices
have a squared worst-case error of at least (j-1)/j. -/
theorem first_cover {j : ℕ} (hj : 1 ≤ j)
    (gap : ∀ T : Finset A, T.card < j → ∃ k, ∀ a ∈ T, k ∉ M a) :
    Real.sqrt (((j:ℝ)-1) / j) ≤ faceScore M j := by
  classical
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  apply score_lower _ hj
  intro T hT ht
  rcases lt_or_eq_of_le ht with hl|he
  · exact point_bad M T (gap T hl) _ ((div_le_iff₀ hj').mpr (by linarith))
  have hp : ∀ a ∈ T, ∃ k, ∀ b ∈ T.erase a, k ∉ M b := by
    intro a ha
    exact gap _ (by rw [Finset.card_erase_of_mem ha,he]; omega)
  choose! f hf using hp
  let p : I → ℝ := fun i => (∑ a ∈ T, pointMass (f a) i) / j
  have hnn (a : A) (i : I) : 0 ≤ pointMass (f a) i := by
    unfold pointMass
    split <;> norm_num
  refine ⟨p,fun i => div_nonneg (Finset.sum_nonneg fun a _ => hnn a i) hj'.le,?_,?_⟩
  · unfold p
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [pointMass, he, hj'.ne']
  · intro a ha
    have hr : (j:ℝ)-1 ≤ ∑ b ∈ T, miss (M a) (pointMass (f b)) := by
      rw [← Finset.add_sum_erase _ _ ha]
      have ht' : ∑ b ∈ T.erase a, miss (M a) (pointMass (f b)) =
          ∑ _b ∈ T.erase a, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hb
        exact miss_point _ (hf b hmem a (Finset.mem_erase.mpr ⟨hne.symm,ha⟩))
      rw [ht',Finset.sum_const,Finset.card_erase_of_mem ha,he,nsmul_eq_mul,mul_one,
          Nat.cast_sub hj,Nat.cast_one]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by
        by_cases h : i ∈ M a <;> simp [h, hnn])
    refine (div_le_div_of_nonneg_right hr hj'.le).trans_eq ?_
    unfold miss p
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ M a <;> simp [h]

end SupportChoice
