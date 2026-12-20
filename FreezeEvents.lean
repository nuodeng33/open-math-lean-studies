module

public import Freeze
public import OneUpdateLaw

@[expose] public section

/-! Replace the existential real threshold in F by finite attained-maximum
tests. All events are Borel. For fixed hidden weights, a row's late set sits
inside just *one* interval: the initial mask fixes the sign and A_c. -/
noncomputable section
open MeasureTheory
namespace MAIS.CoinLine.Mixed
variable {L m : ℕ} {ε η s d : ℝ} {S : Net m} {j : Fin m} {q : Row}

def witness (u : Hidden) (i k : Datum L) : Prop :=
  0 < g u i ∧ 0 < g u k ∧ ∀ a : Datum L, 0 < g u a →
    label a = label i ∧ ∀ b : Datum L, 0 < g u b → ratio u a b ≤ ratio u i k

def gapAt (q : Row) (i k : Datum L) :=
  -label i * q.1 - Real.sqrt (ratio q.2 i k)

theorem pure_finite (U : Hidden → ℝ → Prop) :
    (∃ s d, Pure L q s d ∧ U q.2 (-s * q.1 - d)) ↔
      ∃ i k : Datum L, witness q.2 i k ∧ 0 < gapAt q i k ∧ U q.2 (gapAt q i k) := by
  constructor
  · rintro ⟨y,r,h,hu⟩
    obtain ⟨i,hi,k,hk,he⟩ := h.crit.hit
    have hg : gapAt q i k = -y * q.1 - r := by
      rw [gapAt, h.same i hi, he, Real.sqrt_sq h.crit.pos.le]
    refine ⟨i,k,⟨mem_live.mp hi, mem_live.mp hk, ?_⟩,hg.symm ▸ h.gap,hg.symm ▸ hu⟩
    intro a ha
    refine ⟨(h.same a (mem_live.mpr ha)).trans (h.same i hi).symm, ?_⟩
    intro b hb
    rw [he]
    exact h.crit.bound a (mem_live.mpr ha) b (mem_live.mpr hb)
  · rintro ⟨i,k,⟨hi,hk,hw⟩,hg,hu⟩
    have hr : 0 < ratio q.2 i k := div_pos (mul_pos hi hk) (x_ip_pos _ _)
    refine ⟨label i, Real.sqrt (ratio q.2 i k), ⟨⟨Real.sqrt_pos.mpr hr,?_,?_⟩,?_,hg⟩,hu⟩
    · intro a ha b hb
      rw [Real.sq_sqrt hr.le]
      exact (hw a (mem_live.mp ha)).2 b (mem_live.mp hb)
    · exact ⟨i,mem_live.mpr hi,k,mem_live.mpr hk,(Real.sq_sqrt hr.le).symm⟩
    · exact fun a ha => (hw a (mem_live.mp ha)).1

theorem gate_m (i : Datum L) : Measurable fun q : Row => g q.2 i := by
  unfold g gate; fun_prop

theorem ratio_m (i k : Datum L) : Measurable fun q : Row => ratio q.2 i k :=
  ((gate_m i).mul (gate_m k)).div_const _

theorem pos_m (i : Datum L) : Measurable fun q : Row => 0 < g q.2 i :=
  measurableSet_setOf.mp (measurableSet_lt measurable_const (gate_m i))

theorem witness_m (i k : Datum L) : Measurable fun q : Row => witness q.2 i k :=
  (pos_m i).and ((pos_m k).and (Measurable.forall fun a =>
    (pos_m a).imp (measurable_const.and (Measurable.forall fun b =>
      (pos_m b).imp (measurableSet_setOf.mp
        (measurableSet_le (ratio_m a b) (ratio_m i k)))))))

theorem gap_m (i k : Datum L) : Measurable fun q : Row => gapAt q i k :=
  (measurable_const.mul measurable_fst).sub (ratio_m i k).sqrt

theorem cut_m (L : ℕ) {U : Hidden → ℝ → Prop}
    (hU : ∀ i k : Datum L, Measurable fun q : Row => U q.2 (gapAt q i k)) :
    Measurable fun q : Row => ∃ s d, Pure L q s d ∧ U q.2 (-s * q.1 - d) := by
  simp_rw [pure_finite U]
  exact Measurable.exists fun i => Measurable.exists fun k =>
    (witness_m i k).and ((measurableSet_setOf.mp (measurableSet_lt
      measurable_const (gap_m i k))).and (hU i k))

theorem off_m (L : ℕ) : Measurable fun q : Row => off L q.2 :=
  Measurable.forall fun i => measurableSet_setOf.mp (measurableSet_le (gate_m i) measurable_const)

theorem basin_m (m L : ℕ) : Measurable (Basin L : Net m → Prop) := by
  have hp := cut_m L (U := fun _ _ => True) fun _ _ => measurable_const
  simp only [and_true] at hp
  exact Measurable.forall fun j => ((off_m L).or hp).comp (measurable_pi_apply j)

def band (L : ℕ) (D : ℝ) : Set Row :=
  {q | ∃ s d, Pure L q s d ∧ -s * q.1 - d < norm₁ q.2 / D}

theorem band_m (L : ℕ) (D : ℝ) : MeasurableSet (band L D) := by
  refine (cut_m L (U := fun u z => z < norm₁ u / D) ?_).setOf
  intro i k
  refine measurableSet_setOf.mp (measurableSet_lt (gap_m i k) ?_)
  unfold norm₁
  fun_prop

theorem unique_for_hidden {a b s' d' : ℝ} {u : Hidden}
    (h : Pure L (a,u) s d) (h' : Pure L (b,u) s' d') : s = s' ∧ d = d' := by
  obtain ⟨i,hi,_⟩ := h.crit.hit
  exact ⟨(h.same i hi).symm.trans (h'.same i hi), h.crit.unique h'.crit⟩

theorem single_interval (L : ℕ) (D : ℝ) (u : Hidden) :
    ∃ t : ℝ, (fun a => (a,u)) ⁻¹' band L D ⊆ Set.Icc t (t + norm₁ u / D) := by
  by_cases he : ∃ a, (a,u) ∈ band L D
  · obtain ⟨a,s,d,h,_⟩ := he
    obtain ⟨i,hi,_⟩ := h.crit.hit
    have hs : s = 1 ∨ s = -1 := by rw [← h.same i hi]; unfold label; split <;> simp
    rcases hs with rfl | rfl
    · refine ⟨-d - norm₁ u / D, fun b hb => ?_⟩
      obtain ⟨s',d',h',hl⟩ := hb
      obtain ⟨rfl,rfl⟩ := unique_for_hidden h h'
      have hg := h'.gap
      dsimp at hg hl
      constructor <;> linarith only [hg,hl]
    · refine ⟨d, fun b hb => ?_⟩
      obtain ⟨s',d',h',hl⟩ := hb
      obtain ⟨rfl,rfl⟩ := unique_for_hidden h h'
      have hg := h'.gap
      dsimp at hg hl
      constructor <;> linarith only [hg,hl]
  · exact ⟨0,fun a ha => (he ⟨a,ha⟩).elim⟩

theorem res_m (m : ℕ) (ε : ℝ) (i : Datum L) :
    Measurable fun S : Net m => residual ε S i :=
  measurable_const.div (measurable_const.add
    (measurable_const.mul (measurable_f m (x i))).exp)

theorem live_sum_m (j : Fin m) (r : Datum L → Net m → ℝ)
    (hr : ∀ i, Measurable (r i)) :
    Measurable fun S : Net m => ∑ i ∈ live L (S j).2, r i S := by
  simp only [live, MAIS.O8PureMask.active, Finset.sum_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite ((pos_m i).comp (measurable_pi_apply j)).setOf (hr i) measurable_const

theorem update_m (m L : ℕ) (ε η : ℝ) : Measurable (update L ε η : Net m → Net m) := by
  apply measurable_pi_iff.mpr
  intro j
  have hu : Measurable fun S : Net m => (S j).2 := (measurable_pi_apply j).snd
  have ha : Measurable fun S : Net m => (S j).1 := (measurable_pi_apply j).fst
  have hs := (measurable_const (a := η)).mul ha
  let w (i : Datum L) := fun S : Net m => residual ε S i * label i
  have hw (i : Datum L) : Measurable (w i) := (res_m m ε i).mul_const _
  refine Measurable.prodMk (ha.add (measurable_const.mul ?_))
    ((hu.fst.add (hs.mul ?_)).prodMk
      ((hu.snd.fst.add (hs.mul ?_)).prodMk (hu.snd.snd.add (hs.mul ?_))))
  · exact live_sum_m j (fun i S => w i S * g (S j).2 i)
      (fun i => (hw i).mul ((gate_m i).comp (measurable_pi_apply j)))
  · exact live_sum_m j w hw
  · exact live_sum_m j (fun i S => w i S * (x i).1) (fun i => (hw i).mul_const _)
  · exact live_sum_m j (fun i S => w i S * (x i).2) (fun i => (hw i).mul_const _)

theorem evolve_m (m L : ℕ) (ε η : ℝ) (n : ℕ) :
    Measurable fun S : Net m => evolve L ε η S n := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (update_m m L ε η).comp ih

def late (m L : ℕ) (ε η : ℝ) (K : ℕ) : Set (Net m) :=
  {S | Basin L S ∧ ∃ j, ¬off L (evolve L ε η S K j).2}

theorem late_m (m L : ℕ) (ε η : ℝ) (K : ℕ) : MeasurableSet (late m L ε η K) :=
  ((basin_m m L).and (Measurable.exists fun j =>
    ((off_m L).comp ((measurable_pi_apply j).comp (evolve_m m L ε η K))).not)).setOf

theorem late_subset (m : ℕ) (hv : Valid L ε η) {K : ℕ} (hK : 0 < K) :
    late m L ε η K ⊆ ⋃ j : Fin m, (fun S : Net m => S j) ⁻¹' band L (η * minWeight L ε * K) := by
  rintro S ⟨hb,j,hj⟩
  rcases hb j with h | ⟨s,d,h⟩
  · rw [off_all h K] at hj
    exact (hj h).elim
  · exact Set.mem_iUnion.mpr ⟨j,s,d,h,lt_of_not_ge fun hδ => hj (h.dead_by_l1 hv hb hK hδ)⟩

#print axioms late_m
#print axioms late_subset
#print axioms single_interval
end MAIS.CoinLine.Mixed
