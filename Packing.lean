module

public import PositiveNoise

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Samples
open Metric Module Classical
variable {α F : Type*} [MetricSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {r : ℝ}

def separated (r : ℝ) (D : Finset α) := ∀ a ∈ D, ∀ b ∈ D, a ≠ b → r ≤ dist a b

theorem packing_bound (f : α → F) (hi : ∀ a b, dist (f a) (f b) = dist a b)
    (hb : ∀ a, ‖f a‖ ≤ 1) (hr : 0 < r) (D : Finset α) (hd : separated r D) :
    (D.card:ℝ) ≤ (1 + 2 / r) ^ finrank ℝ F := by
  let μ := (Measure.addHaar : Measure F)
  have ht : 0 < r / 2 := by positivity
  have hm : 0 < μ.real (ball 0 (r/2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ ht).ne' measure_ball_lt_top.ne
  have hh : (↑D : Set α).PairwiseDisjoint (fun a => ball (f a) (r/2)) := by
    intro a ha b hb h
    exact ball_disjoint_ball (by rw [hi];linarith [hd a ha b hb h])
  have hs : (⋃ a ∈ D, ball (f a) (r/2)) ⊆ ball (0:F) ((1+2/r)*(r/2)) := by
    intro y hy
    obtain ⟨a,_,ha⟩ := mem_iUnion₂.mp hy
    have he : (1+2/r)*(r/2) = r/2+1 := by field_simp
    rw [he]
    apply (dist_triangle y (f a) 0).trans_lt
    rw [dist_zero_right]
    exact add_lt_add_of_lt_of_le (mem_ball.mp ha) (hb a)
  have hx := measureReal_mono (μ := μ) hs (measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hh (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)] at hx
  simp_rw [Measure.addHaar_real_ball_center μ] at hx
  rw [Finset.sum_const,nsmul_eq_mul] at hx
  have he : μ.real (ball (0:F) ((1+2/r)*(r/2))) =
      (1+2/r)^finrank ℝ F * μ.real (ball 0 (r/2)) := by
    rw [Measure.real_def,Measure.addHaar_ball_mul_of_pos μ _ (by positivity),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  exact le_of_mul_le_mul_right (hx.trans_eq he) hm

theorem bounded_net (f : α → F) (hi : ∀ a b, dist (f a) (f b) = dist a b)
    (hb : ∀ a, ‖f a‖ ≤ 1) (hr : 0 < r) :
    ∃ D : Finset α, (D.card:ℝ) ≤ (1 + 2 / r) ^ finrank ℝ F ∧ ∀ a, ∃ b ∈ D, dist a b ≤ r := by
  classical
  by_contra h
  have aux (N : ℕ) : ∃ D : Finset α, D.card = N ∧ separated r D := by
    induction N with
    | zero => exact ⟨∅,rfl,by simp [separated]⟩
    | succ k ih =>
      obtain ⟨D,hD,hd⟩ := ih
      have hn : ¬ ∀ a, ∃ b ∈ D, dist a b ≤ r :=
        fun he => h ⟨D,packing_bound f hi hb hr D hd,he⟩
      push_neg at hn
      obtain ⟨a,ha⟩ := hn
      have ha' : a ∉ D := fun hx => (ha a hx).not_ge (by rw [dist_self]; exact hr.le)
      refine ⟨insert a D,by rw [Finset.card_insert_of_notMem ha',hD],?_⟩
      intro b hb' c hc' hj
      rcases Finset.mem_insert.mp hb' with rfl|hb0
      · rcases Finset.mem_insert.mp hc' with rfl|hc'
        · exact (hj rfl).elim
        exact (ha c hc').le
      rcases Finset.mem_insert.mp hc' with rfl|hc'
      · rw [dist_comm]
        exact (ha b hb0).le
      exact hd b hb0 c hc' hj
  obtain ⟨N,hN⟩ := exists_nat_gt ((1 + 2 / r) ^ finrank ℝ F)
  obtain ⟨D,rfl,hd⟩ := aux N
  exact hN.not_ge (packing_bound f hi hb hr D hd)

theorem dictionary_net (n m : ℕ) (hr : 0 < r) :
    ∃ D : Finset (Dict (Ambient n) m), (D.card:ℝ) ≤ (1 + 2 / r) ^ (n*m) ∧
      ∀ U, ∃ W ∈ D, dist U W ≤ r := by
  let f (U : Dict (Ambient n) m) (j : Fin m) : Ambient n := U j
  have hi (U W : Dict (Ambient n) m) : dist (f U) (f W) = dist U W := by
    rw [dist_pi_def,dist_pi_def]
    rfl
  have hb (U) : ‖f U‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (unit_norm (U i)).le
  have he : finrank ℝ (Fin m → Ambient n) = n*m := by
    rw [finrank_pi_fintype]
    simp [Ambient,Nat.mul_comm]
  exact he ▸ bounded_net f hi hb hr

#print axioms dictionary_net
end Samples
end Dictionary
