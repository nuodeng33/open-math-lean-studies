module

public import StructureCompetition.Intrinsic.Reweight

/-! A common scale contracts bad coordinates and controls every upper sum throughout the motion. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Marked
open RealProjection SemiGeometry Metric
open scoped Classical
variable {V : Type} [Fintype V] [PartialOrder V]
  {x y : V → ℝ} {K : Set (V → ℝ)} {D : Set V}

variable {t s : ℝ}

def factor (D : Set V) (t : ℝ) (x : V → ℝ) := (1-t) / mass D t x

omit [PartialOrder V] in
lemma factor_bounds (hn : normalized x) (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 < mass D t x) :
    factor D t x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ht.2) hp.le,(div_le_one hp).mpr (mass_floor D hn ht.1)⟩

omit [PartialOrder V] in
lemma scaled (D : Set V) {i : V} (bad : i ∉ D) (t : ℝ) (x : V → ℝ) :
    normalize D t x i = factor D t x * x i := by
  rw [normalize,weight,ite_eq_right bad,factor]
  ring

omit [PartialOrder V] in
lemma lower_coordinate (hn : normalized x) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : 0 < mass D t x) (i : V) :
    factor D t x * x i ≤ normalize D t x i := by
  rw [factor,normalize,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (weight_floor D hn ht.1 i) hp.le

lemma scale_bound {k : ℕ} (hk : 0 < k) (hn : normalized x) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : 0 < mass D t x) {i : V} (hi : i ∉ D)
    (hs : 0 ≤ s) (hv : s*x i^k ≤ ∑ j ∈ higher i, x j) :
    s*normalize D t x i^k ≤ ∑ j ∈ higher i, normalize D t x j := by
  have bound := factor_bounds hn ht hp
  have hk' := pow_le_pow_of_le_one bound.1 bound.2 (show 1 ≤ k from hk)
  rw [pow_one] at hk'
  rw [scaled D hi,mul_pow]
  calc
    _ = (factor D t x)^k * (s*x i^k) := by ring
    _ ≤ factor D t x * (s*x i^k) :=
      mul_le_mul_of_nonneg_right hk' (mul_nonneg hs (pow_nonneg (hn.1 i) k))
    _ ≤ factor D t x * (∑ j ∈ higher i, x j) := mul_le_mul_of_nonneg_left hv bound.1
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => lower_coordinate hn ht hp j

lemma move_height (g : Guard K) (hx : x ∈ K) (hy : normalize D t x ∈ K)
    (hn : normalized x) (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 < mass D t x)
    {k : ℕ} (hk : 0 < k) (hs : s ∈ (rule g D).vertical k x) :
    s ∈ (rule g D).vertical k (normalize D t x) := by
  obtain ⟨a,b⟩ := (vertical_iff g hx hn hk).mp hs
  exact (vertical_iff g hy (normalized_move hn ht hp) hk).mpr
    ⟨a,fun i hi => scale_bound hk hn ht hp hi a.1 (b i hi)⟩

lemma one_height (g : Guard K) (hy : normalize D 1 x ∈ K)
    (hn : normalized (normalize D 1 x)) {k : ℕ} (hk : 0 < k) :
    1 ∈ (rule g D).vertical k (normalize D 1 x) := by
  refine (vertical_iff g hy hn hk).mpr ⟨⟨zero_le_one,le_rfl⟩,fun i hi => ?_⟩
  have eq : normalize D 1 x i = 0 := by rw [normalize,finish D hi,zero_div]
  rw [eq,zero_pow hk.ne',one_mul]
  exact Finset.sum_nonneg fun j _ => hn.1 j

end Marked

end
end StructureCompetition.Intrinsic
