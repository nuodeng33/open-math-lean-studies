module

public import MAISDecayCover

@[expose] public section

/-! The actual network is a finite closed cover by weak ReLU masks.
Ties admit either value. No independence of the gate equations is assumed. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

def wallSet (m : BitGate ι G) : Set (Weights ι G) :=
  {z | ∀ i a b, if m i a b then 0 ≤ z.1 i a + z.2.1 i b else z.1 i a + z.2.1 i b ≤ 0}

theorem closed_charts (r : ℝ) :
    ClosedCover (energy (ι:=ι) (G:=G) r) (chartEnergy r) wallSet := by
  refine ⟨(energy_charts r).smooth,fun m => ?_,fun m z hz => ?_,fun z => ?_⟩
  · simp only [wallSet,setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b => ?_
    by_cases hm : m i a b
    · simp only [if_pos hm]; exact isClosed_le continuous_const (by fun_prop)
    · simp only [if_neg hm]; exact isClosed_le (by fun_prop) continuous_const
  · have he : networkLogits z.1 z.2.1 z.2.2 =
        maskedLogit (fun i a b => if m i a b then 1 else 0) z := by
      funext a b c
      unfold networkLogits maskedLogit
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := hz i a b
      by_cases hm : m i a b
      · simp only [if_pos hm] at h ⊢
        rw [max_eq_right h,one_mul,mul_comm]
      · simp only [if_neg hm] at h ⊢
        rw [max_eq_left h, zero_mul,zero_mul,mul_zero]
    unfold energy decayObjective networkCrossEntropy
    rw [he]
    rfl
  · refine ⟨fun i a b => decide (0 < z.1 i a + z.2.1 i b),fun i a b => ?_⟩
    simp only [decide_eq_true_eq]
    split
    · exact le_of_lt ‹_›
    · exact not_lt.mp ‹_›

def mixedMap (y : Weights ι G) : Weights ι G →L[ℝ] Gate ι G where
  toFun z i a b := if y.1 i a + y.2.1 i b = 0 then z.1 i a + z.2.1 i b else 0
  map_add' x z := by
    funext i a b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    split <;> ring
  map_smul' a z := by
    funext i u v
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring
  cont := by
    refine continuous_pi fun i => continuous_pi fun a => continuous_pi fun b => ?_
    by_cases h : y.1 i a + y.2.1 i b = 0
    · simp only [if_pos h]; fun_prop
    · simp only [if_neg h]; exact continuous_const

omit [Group G] [Fintype G] [Fintype ι] in
theorem mixed_self (y : Weights ι G) : mixedMap y y = 0 := by
  funext i a b
  change (if y.1 i a + y.2.1 i b = 0 then y.1 i a + y.2.1 i b else 0) = 0
  split <;> first | assumption | rfl

omit [Group G] [Fintype G] [Fintype ι] in
theorem mixed_eq {y v z : Weights ι G} (he : mixedMap y v = mixedMap y z)
    {i : ι} {a b : G} (h : y.1 i a + y.2.1 i b = 0) :
    v.1 i a + v.2.1 i b = z.1 i a + z.2.1 i b := by
  simpa [mixedMap,h] using congrFun (congrFun (congrFun he i) a) b

omit [Group G] in
theorem mixed_face (y : Weights ι G) :
    ∀ᶠ z in 𝓝 y, mixedMap y z = 0 → ∀ m, y ∈ wallSet m → z ∈ wallSet m := by
  have H : ∀ᶠ z in 𝓝 y, ∀ i a b,
      (0 < y.1 i a + y.2.1 i b → 0 < z.1 i a + z.2.1 i b) ∧
      (y.1 i a + y.2.1 i b < 0 → z.1 i a + z.2.1 i b < 0) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    have hc : Continuous (fun z : Weights ι G => z.1 i a + z.2.1 i b) := by fun_prop
    rcases lt_trichotomy (y.1 i a + y.2.1 i b) 0 with h|h|h
    · filter_upwards [(hc.continuousAt (x:=y)).eventually (gt_mem_nhds h)] with z hz
      exact ⟨fun hn => (not_lt_of_ge hn.le h).elim,fun _ => hz⟩
    · exact Eventually.of_forall (fun _ => by simp [h])
    · filter_upwards [(hc.continuousAt (x:=y)).eventually (lt_mem_nhds h)] with z hz
      exact ⟨fun _ => hz,fun hn => (not_lt_of_ge hn.le h).elim⟩
  filter_upwards [H] with z hz he m hm i a b
  have hh := hm i a b
  by_cases h : y.1 i a + y.2.1 i b = 0
  · rw [mixed_eq (he.trans (mixed_self y).symm) h,h]
    simp
  by_cases hmb : m i a b <;> simp only [hmb, if_true, Bool.false_eq_true, if_false] at hh ⊢
  · exact ((hz i a b).1 (lt_of_le_of_ne hh (Ne.symm h))).le
  · exact ((hz i a b).2 (lt_of_le_of_ne hh h)).le

def Sharp (r δ : ℝ) (y : Weights ι G) : Prop :=
  ∀ m, y ∈ wallSet m → ∀ v : Weights ι G, (∀ i a b, y.1 i a + y.2.1 i b = 0 →
      if m i a b then 0 ≤ v.1 i a + v.2.1 i b else v.1 i a + v.2.1 i b ≤ 0) →
    δ * ‖mixedMap y v‖ ≤ fderiv ℝ (chartEnergy r m) y v

theorem Sharp.normal {r δ : ℝ} {y : Weights ι G} (h : Sharp r δ y) (hδ : 0 < δ) :
    ∃ P : Weights ι G →L[ℝ] Weights ι G, P y = y ∧ (∀ z, mixedMap y (P z) = 0) ∧
      ∃ η > (0:ℝ), ∀ᶠ z in 𝓝 y, mixedMap y z ≠ 0 →
        energy r (P z) < energy r z ∧ ∀ p ∈ clarkeHull (energy r) z, η ≤ ‖p‖ := by
  have c := closed_charts (G:=G) (ι:=ι) r
  apply c.normal _ (mixed_self y) (mixed_face y) hδ
  filter_upwards [c.shrink y] with z hz i hi v he
  rw [← he]
  apply h i (hz i hi)
  intro k a b h0
  rw [mixed_eq he h0]
  exact hi k a b

#print axioms closed_charts
#print axioms Sharp.normal
end
end MAIS.Decay
