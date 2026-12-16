import ParityHistAlive
/-! Terminal s need not already belong to the target interval at a finite
iterate. Use exactly the remaining quadratic drift to widen the test. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable {P : Guard ι} {T U : Set ℝ}

open scoped Topology
variable {a b : ℝ} {f : ℕ → Base → ℝ} {l : Base → ℝ} {v : Base}

def agrees (D : Dynamics ι) (P : Guard ι) (r : ℝ) (f : ℕ → Base → ℝ) :=
  ∀ (n : ℕ) (w : Fin n → ι) (v : Base), (∀ i, run D w r v i ∈ slab D) →
    keep D P w r v 0 → f n v = (term D w r v).1

theorem follows_of_agrees (h : agrees D P r f) : follows D P r T n (f n) :=
  fun w v hv => h n w v hv.1.1 hv.2.2

theorem every_iff_alive (h : agrees D P r f) (ht : Room D r T) (n : ℕ) :
    every D P T r n = alive D P r n ∩ f n ⁻¹' T := by
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hv
    exact ⟨⟨w,hw.1.1,hw.2.2⟩,show f n v ∈ T by rw [h n w v hw.1.1 hw.2.2];exact hw.2.1⟩
  · rintro ⟨⟨w,hw,hk⟩,hv⟩
    change f n v ∈ T at hv
    rw [h n w v hw hk] at hv
    exact Set.mem_iUnion.mpr ⟨w,⟨hw,ht.1,(hw _).2.2,ht.2 _ hv⟩,hv,hk⟩

def window (D : Dynamics ι) (r a b : ℝ) (n : ℕ) :=
  Set.Icc (a - band D r n) (b + band D r n)

theorem band_limit (D : Dynamics ι) (r : ℝ) : Tendsto (band D r) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one D.hρ D.hρ1
  simpa only [band,bound,mul_zero,zero_pow (by decide : 2 ≠ 0)] using
    (((h.const_mul r).pow 2).const_mul D.A)

theorem band_mono (D : Dynamics ι) (hr : 0 ≤ r) : Antitone (band D r) := by
  intro j n hj
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bounds D hr n).1
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one D.hρ D.hρ1.le hj) hr) _) D.hA

theorem window_mono (D : Dynamics ι) (hr : 0 ≤ r) (a b : ℝ) :
    Antitone (window D r a b) := fun _ _ hj =>
  Set.Icc_subset_Icc (sub_le_sub_left (band_mono D hr hj) _)
    (add_le_add_left (band_mono D hr hj) _)

theorem window_iInter (D : Dynamics ι) (hr : 0 ≤ r) (a b : ℝ) :
    (⋂ n, window D r a b n) = Icc a b := by
  ext s
  rw [Set.mem_iInter]
  constructor
  · intro h
    have hl := (band_limit D r).const_sub a
    have hu := (band_limit D r).const_add b
    rw [sub_zero] at hl
    rw [add_zero] at hu
    exact ⟨le_of_tendsto hl (Eventually.of_forall fun n => (h n).1),
      ge_of_tendsto hu (Eventually.of_forall fun n => (h n).2)⟩
  · intro h n
    have hi := (bounds D hr n).2.2.1
    exact ⟨(sub_le_self _ hi).trans h.1,h.2.trans (le_add_of_nonneg_right hi)⟩

end MAIS.CoinLine.Parity.History

