module

public import TiltCone
public import TiltDisk

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Tilt
open Trials Metric

variable {W : Dict E 2}

def L (x : E) := ⟪(yray:E),x⟫ + ⟪(xray:E),x⟫/8

theorem L_add (a b : E) : L (a+b) = L a + L b := by
  simp only [L,inner_add_right]; ring
theorem L_sub (a b : E) : L (a-b) = L a - L b := by
  simp only [L,inner_sub_right]; ring

theorem L_bound (x : E) : L x ≤ 9/8 * ‖x‖ := by
  have h (u : D) : ⟪(u:E),x⟫ ≤ ‖x‖ := by simpa using cs (u:E) x
  unfold L
  linarith [h yray,h xray]

theorem half (h : Recovers truth W (1/200)) (j : Fin 2) : 0 ≤ L (W j:E) := by
  obtain ⟨τ,hτ⟩ := h
  obtain ⟨i,rfl⟩ := τ.surjective j
  have hs := norm_sub_sq_real (W (τ i):E) (truth i:E)
  rw [unit_norm,unit_norm] at hs
  have hn : ‖(W (τ i):E)-(truth i:E)‖ ≤ 1/10 := by nlinarith [hτ i]
  have hi := L_bound ((truth i:E) - (W (τ i):E))
  rw [L_sub,norm_sub_rev] at hi
  have he : (1:ℝ)/8 ≤ L (truth i:E) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      norm_num [L,truth,yray,xray,dot]
  linarith

theorem cone (h : Recovers truth W (1/200)) {a : Code 2} (ha : 0 ≤ a) : 0 ≤ L (fit W a) := by
  have hh (j) : 0 ≤ a j * L (W j:E) := mul_nonneg (ha j) (half h j)
  rw [fit,Fin.sum_univ_two,L_add]
  unfold L at hh ⊢
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
  linarith [hh 0,hh 1]

theorem low_cost (hl : 0 < lam) (h : Recovers truth W (1/200)) {z : E} (hz : z ∈ disk) :
    1/128 ≤ loss lam ((xray:E)+z) W := by
  obtain ⟨a,ha⟩ := min_exists hl ((xray:E)+z) W
  have hx : L (xray:E) = 1/8 := by norm_num [L,xray,yray,dot]
  have hc : L center = -1/3 := by
    norm_num [L,center,real_inner_smul_right,xray,yray,dot]
  have he := L_bound (z-center)
  rw [L_sub,hc] at he
  have hh := L_bound (fit W a - ((xray:E)+z))
  rw [L_sub,L_add,hx,norm_sub_rev] at hh
  have hn : 1/8 < ‖(xray:E)+z-fit W a‖ := by linarith [mem_disk hz,cone h ha.1]
  rw [← ha.2,cost]
  nlinarith [mul_nonneg hl.le (mass_nonneg ha.1)]

#print axioms low_cost
end Tilt
end Dictionary
