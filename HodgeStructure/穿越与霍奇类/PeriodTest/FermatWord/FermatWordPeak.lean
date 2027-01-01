import FermatWordWaves
import FermatWordLine
import Mathlib.Topology.Algebra.Order.Floor

namespace FermatWord
noncomputable section

variable {I : Type} [Fintype I]

def amp (x : ℝ) : ℝ := (1 + (phase x).re) / 2

theorem amp_range (x : ℝ) : 0 ≤ amp x ∧ amp x ≤ 1 := by
  have h := Complex.abs_re_le_norm (phase x)
  rw [phase_norm,abs_le] at h
  unfold amp
  constructor <;> linarith

theorem amp_top (x : ℝ) : amp x = 1 ↔ phase x = 1 := by
  constructor
  · intro h
    unfold amp at h
    have e : (phase x).re = 1 := by linarith
    have n := Complex.normSq_eq_norm_sq (phase x)
    rw [Complex.normSq_apply,phase_norm,e] at n
    apply Complex.ext
    · exact e
    · rw [Complex.one_im]
      nlinarith
  · intro h
    unfold amp
    rw [h,Complex.one_re]
    norm_num

theorem amp_expand (x : ℝ) :
    ((amp x : ℝ) : ℂ) = (1:ℂ)/2 + (1:ℂ)/4 * (phase x + phase (-x)) := by
  have hn : phase (-x) = starRingEnd ℂ (phase x) := by
    simp [phase,← Complex.exp_conj, map_ofNat]
  rw [hn, Complex.add_conj]
  unfold amp
  push_cast
  ring

theorem coord (i : I) (t : ℝ) : Waves (fun z : I → ℝ => (amp (z i - t) : ℂ)) := by
  classical
  let h : I → ℤ := fun j => if i = j then 1 else 0
  have eqn (z : I → ℝ) : dot h z = z i := by simp [dot,h]
  have en (z : I → ℝ) : dot (-h) z = -z i := by
    rw [← eqn z]
    simp [dot]
  have hp : Waves (fun z : I → ℝ => phase (z i - t)) := by
    have hq := atom (phase (-t)) h
    simp_rw [eqn,← phase_add, add_comm (-t), ← sub_eq_add_neg] at hq
    exact hq
  have hn : Waves (fun z : I → ℝ => phase (-(z i - t))) := by
    have hq := atom (phase t) (-h)
    simp_rw [en,← phase_add] at hq
    simp_rw [neg_sub, sub_eq_add_neg]
    exact hq
  simp_rw [amp_expand]
  exact (waves_const _).add ((waves_const _).mul (hp.add hn))

def peak (b z : I → ℝ) : ℝ := ∏ i, amp (z i - b i)

theorem peak_poly (b : I → ℝ) (L : ℕ) :
    Waves (fun z => ((peak b z ^ L : ℝ) : ℂ)) := by
  have hp := waves_prod (fun i z => (amp (z i - b i) : ℂ))
    (fun i => coord i (b i)) Finset.univ
  simpa only [peak, Complex.ofReal_pow,Complex.ofReal_prod] using hp.pow L

theorem peak_cont (b : I → ℝ) : Continuous (peak b) := by
  unfold peak amp phase
  fun_prop

theorem peak_range (b z : I → ℝ) : 0 ≤ peak b z ∧ peak b z ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (amp_range _).1),
   Finset.prod_le_one₀ (fun _ _ => (amp_range _).1) (fun _ _ => (amp_range _).2)⟩

theorem peak_self (b : I → ℝ) : peak b b = 1 := by
  simp [peak, (amp_top 0).mpr phase_zero]

theorem peak_top (b z : I → ℝ) (hz : peak b z = 1) (i : I) : phase (z i - b i) = 1 := by
  classical
  have he : peak b z ≤ amp (z i - b i) := by
    unfold peak
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (amp_range _).1
      (Finset.prod_le_one₀ (fun _ _ => (amp_range _).1) (fun _ _ => (amp_range _).2))
  exact (amp_top _).mp (le_antisymm (amp_range _).2 (hz ▸ he))



open Filter Topology

theorem age_closed (c : ℝ) : IsClosed {z : I → ℝ | ConstantAge c z} := by
  classical
  rw [isClosed_iff_frequently]
  intro x hx hn
  have ht (i : I) : ContinuousAt (fun z : I → ℝ => Int.fract (z i)) x := by
    have hne : x i ≠ (⌊x i⌋ : ℝ) := sub_ne_zero.mp (hn i)
    exact (continuousAt_fract hne).comp (f := fun z : I → ℝ => z i) (x := x) (continuous_apply i).continuousAt
  have hs (S : Finset I) : ContinuousAt (fun z : I → ℝ => ∑ i ∈ S, Int.fract (z i)) x := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (ht j).add ih
  by_contra h
  apply hx
  have hnz : ∀ᶠ z : I → ℝ in 𝓝 x, ∀ i, Int.fract (z i) ≠ 0 :=
    eventually_all.mpr fun i => (ht i).eventually_ne (hn i)
  filter_upwards [hnz,(hs Finset.univ).eventually_ne h] with z hz hs'
  intro he
  exact hs' (he hz)

theorem age_congr (c : ℝ) {x y : I → ℝ} (hxy : ∀ i, Int.fract (x i) = Int.fract (y i))
    (hx : ConstantAge c x) : ConstantAge c y := by
  unfold ConstantAge at *
  simp_rw [hxy] at hx
  exact hx

theorem peak_congr (b : I → ℝ) {x y : I → ℝ}
    (hxy : ∀ i, Int.fract (x i) = Int.fract (y i)) : peak b x = peak b y := by
  have hp (a v : ℝ) : amp (Int.fract a - v) = amp (a-v) := by
    have h : Int.fract a - v = a-v + (-⌊a⌋ : ℤ) := by
      rw [Int.fract,Int.cast_neg]
      ring
    rw [h]
    unfold amp
    rw [phase_add, (phase_int _).mpr ⟨_,rfl⟩, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hp (x i), hxy, hp]

theorem peak_gap (c : ℝ) (b : I → ℝ) (hb : ¬ ConstantAge c b) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z, ConstantAge c z → peak b z ≤ r := by
  let K := Set.Icc (0:I → ℝ) 1 ∩ {z | ConstantAge c z}
  have hc : IsCompact K := isCompact_Icc.inter_right (age_closed c)
  have reduce (z : I → ℝ) (hz : ConstantAge c z) : (fun i => Int.fract (z i)) ∈ K := by
    refine ⟨⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩,
          age_congr c (x := z) (fun i => ?_) hz⟩
    exact (Int.fract_fract _).symm
  by_cases hn : K.Nonempty
  · obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn hn (peak_cont b).continuousOn
    refine ⟨peak b y,(peak_range b y).1,(peak_range b y).2.lt_of_ne ?_, ?_⟩
    · intro h
      apply hb
      refine age_congr c (x := y) (fun i => ?_) hy.2
      obtain ⟨u,hu⟩ := (phase_int _).mp (peak_top b y h i)
      rw [(sub_eq_iff_eq_add'.mp hu),Int.fract_add_intCast]
    · intro z hz
      have hm := hmax (reduce z hz)
      exact (peak_congr b (x := z) (y := fun i => Int.fract (z i))
        (fun i => (Int.fract_fract _).symm)).trans_le hm
  · exact ⟨0,le_rfl,zero_lt_one,fun z hz => (hn ⟨_,reduce z hz⟩).elim⟩


end
end FermatWord
