module

public import StructureCompetition.Intrinsic.Rapid

/-! Uniform power bounds survive one Horner step. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry Polynomial
open scoped Polynomial
variable {n N K : ℕ} {E : Type}

theorem lower_add {p : E} {a : E × Chain (n+1) → ℝ} {b : E × Chain n → ℝ}
    (ha : Continuous (fun x : Chain (n+1) => a (p,x))) (hb : LowerAt K b p)
    (h : K < N) :
    LowerAt N (fun x => last x.2 * a x + b (x.1,front x.2)) p := by
  have cont : Continuous (fun z : Chain (n+2) =>
      last (front z) * (1 + |a (p,drop z)|)) :=
    (continuous_last.comp continuous_front).mul
      (continuous_const.add (ha.comp continuous_drop).abs)
  have start : last (front (0 : Chain (n+2))) * (1 + |a (p,drop (0 : Chain (n+2)))|) < 1 := by
    change (0:ℝ) * _ < 1
    simp
  have hp : Tendsto (front (n := n+1)) (𝓝 0) (𝓝 0) := continuous_front.continuousAt
  obtain ⟨J,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt h))
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds start),hp.eventually hb]
      with z hs hz ht
  have hb' := ht.init.bounds
  exact dominate hb'.1 hb'.2 ht.bounds.1 (ht.mono h).step
    (hz (ht.init.mono h.le)) hs.le

theorem horner [TopologicalSpace E] {a : E × Chain (n+1) → ℝ} {b : E × Chain n → ℝ}
    (ha : Uniform a) (hb : Uniform b) (hc : Continuous a) :
    Uniform (fun x => last x.2 * a x + b (x.1,front x.2)) := by
  obtain ⟨A,_,hA⟩ := ha
  obtain ⟨B,_,hB⟩ := hb
  refine ⟨max A B+1,Nat.succ_pos _,fun p => ?_⟩
  rcases hB p with h₀|h₁
  · rcases hA p with h₂|h₂
    · exact Or.inl (fun x => by simp [h₀,h₂])
    right
    filter_upwards [h₂.mono (le_max_left A B)] with z hz ht
    have le := hz (ht.mono (Nat.le_succ _))
    rw [h₀,add_zero,abs_mul,show last (drop z) = last z from rfl,
      abs_of_pos ht.bounds.1,pow_succ,mul_comm (last z)]
    exact mul_le_mul_of_nonneg_right le ht.bounds.1.le
  exact Or.inr (lower_add (hc.comp (continuous_const.prodMk continuous_id)) h₁
    (Nat.lt_succ_of_le (le_max_right _ _)))

end PowerEstimate

end
end StructureCompetition.Intrinsic
