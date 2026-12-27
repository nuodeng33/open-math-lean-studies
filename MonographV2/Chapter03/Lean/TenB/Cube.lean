module

public import TenB.Wire

/-! A closed coefficient cube and its reflected points are covered simultaneously. -/
@[expose] public section
namespace MultiplicationBudget.TenB
open OrderedB BBoxes MatrixCertificates.Dyadic Cubic32
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 48000

def base : Slots ℝ := fun i => scaled (target i)

lemma eta_pos : 0 < scaled eta := by norm_num [scaled,eta,scale]

lemma scale_neg (a : ℤ) : scaled (-a) = -scaled a := by
  rw [scaled,scaled,Int.cast_neg,neg_div]

lemma scale_sub (a b : ℤ) : scaled (a-b) = scaled a - scaled b := by
  rw [scaled,scaled,scaled,Int.cast_sub,sub_div]

lemma target_even : ∀ i : Fin 33, (-1 : ℤ)^i.val * target i = target i := by
  decide +kernel

lemma base_fix (i : Fin 33) : (-1 : ℝ)^i.val * base i = base i := by
  have h := congrArg scaled (target_even i)
  rw [scaled,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_div_assoc] at h
  exact h

lemma near_flip {y : Slots ℝ} (hy : Near y) : Near (reflectY y) := by
  intro i
  change |base i - (-1 : ℝ)^i.val*y i| ≤ _
  rw [←base_fix i,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hy i

lemma near_ball {y : Slots ℝ} (hy : y ∈ Metric.ball base (scaled eta)) : Near y := by
  intro i
  have hl : ‖base-y‖ < scaled eta := by
    rw [← dist_eq_norm,dist_comm]
    exact Metric.mem_ball.mp hy
  have he := (norm_le_pi_norm (base-y) i).trans hl.le
  rw [Pi.sub_apply,Real.norm_eq_abs] at he
  exact he

lemma reflected (z : Fin 33 → ℤ) (hz : Reaches z) {y : Slots ℝ} (hy : Near y) :
    ∃ a : Slots ℝ, vec (raw a) = y ∧ |a 2 - scaled (-(z 2))| ≤ scaled radius := by
  obtain ⟨b,hb,hn⟩ := neighbor z hz (near_flip hy)
  refine ⟨flip b,?_,?_⟩
  · rw [outputs_flip,hb,reflect_twice]
  rw [scale_neg,show flip b 2 = -b 2 from rfl,show -b 2 - -scaled (z 2) = -(b 2-scaled (z 2)) by ring,abs_neg]
  exact hn

abbrev Idx := Fin 5 × Bool
abbrev Five := Fin 5 → Fin 33 → ℤ

def marker (z : Five) (i : Idx) := if i.2 then -(z i.1 2) else z i.1 2

def Separated (z : Five) := ∀ i j : Idx, i ≠ j → 2*radius < |marker z i - marker z j|

lemma attain (z : Five) (hz : ∀ i, Reaches (z i)) {y : Slots ℝ} (hy : Near y) (i : Idx) :
    ∃ a : Slots ℝ, vec (raw a) = y ∧ |a 2 - scaled (marker z i)| ≤ scaled radius := by
  rcases i with ⟨j,b⟩
  cases b
  · exact neighbor (z j) (hz j) hy
  exact reflected (z j) (hz j) hy

end
end MultiplicationBudget.TenB
