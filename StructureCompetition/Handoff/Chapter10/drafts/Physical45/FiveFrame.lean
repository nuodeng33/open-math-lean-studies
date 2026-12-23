module

public import StructureCompetition.Physical45.SolveCubic

/-! Shared inputs of the five-mark fiber and the nonzero fourth pivot. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

def alpha5 : ℝ := 717646291492537771158176896608/58746472877485192102129224657941
def lambda5 : ℝ := -8617492270331636705560611251937/117492945754970384204258449315882
def slope5 : ℝ := -22267421887161851952353000651/3708766364302520781179208768

def shared5 (k : ℝ) : Eleven :=
  ![k,
    (-1/3)*k,
    (-671/516)*k,
    (-22267421887161851952353000651/3708766364302520781179208768)*k^2,
    (22267421887161851952353000651/11126299092907562343537626304)*k^2,
    (78530178816649377588978155789/22252598185815124687075252608)*k^2,
    97385463790863231891283689728029/117492945754970384204258449315882,
    21885999187235782050685213399843/469971783019881536817033797263528,
    -1,
    -5,
    3]

def scaled (k : ℝ) (d : Thirteen) : Thirteen :=
  ![d 0, d 1, d 2, k*d 3, k*d 4, k^2*d 5, k^2*d 6, d 7, d 8, d 9, d 10, k*d 11, k^2*d 12]

def unscaled (k : ℝ) (d : Thirteen) : Thirteen :=
  ![d 0, d 1, d 2, k⁻¹*d 3, k⁻¹*d 4, k⁻¹^2*d 5, k⁻¹^2*d 6, d 7, d 8, d 9, d 10, k⁻¹*d 11, k⁻¹^2*d 12]

lemma scale_eq {k : ℝ} (h : k ≠ 0) (d : Thirteen) : scaled k (unscaled k d) = d := by
  funext i
  fin_cases i <;> norm_num [scaled,unscaled,inv_pow,h,mul_inv_cancel_left₀]

lemma alpha5_pos : 0 < alpha5 := by norm_num [alpha5]
lemma k_ne {k : ℝ} (h : k^3 = alpha5) : k ≠ 0 :=
  fun e => (ne_of_gt alpha5_pos) <| by rw [← h,e];norm_num

lemma n_of_k {k n : ℝ} (hk : k^3 = alpha5) (hn : k*n = lambda5) : n = slope5*k^2 := by
  apply mul_left_cancel₀ (k_ne hk)
  rw [hn,show k*(slope5*k^2) = slope5*k^3 by ring,hk]
  norm_num [alpha5,lambda5,slope5]

variable {z : Marks45.Chart}

lemma Incidence.k (h : Incidence z fiveTarget) : z.1 0 ^ 3 = alpha5 := h.spine.solve.cube
lemma Incidence.n (h : Incidence z fiveTarget) : z.1 3 = slope5 * (z.1 0)^2 :=
  n_of_k h.k h.spine.solve.product

lemma Incidence.shared (h : Incidence z fiveTarget) : z.1 = shared5 (z.1 0) := by
  funext i
  fin_cases i
  · change z.1 0 = (z.1 0)
    rfl
  · change z.1 1 = (-1/3)*(z.1 0)
    rw [h.first.lead]
    ring
  · change z.1 2 = (-671/516)*(z.1 0)
    rw [h.first.res]
    ring
  · change z.1 3 = (-22267421887161851952353000651/3708766364302520781179208768)*(z.1 0)^2
    rw [h.n]
    unfold slope5
    ring
  · change z.1 4 = (22267421887161851952353000651/11126299092907562343537626304)*(z.1 0)^2
    rw [h.second.lead,h.n]
    unfold slope5
    ring
  · change z.1 5 = (78530178816649377588978155789/22252598185815124687075252608)*(z.1 0)^2
    rw [h.second.res,h.n]
    unfold slope5
    ring
  · change z.1 6 = 97385463790863231891283689728029/117492945754970384204258449315882
    rw [h.scale five_top,h.spine.solve.product]
    ring
  · change z.1 7 = 21885999187235782050685213399843/469971783019881536817033797263528
    rw [h.spine.solve.ell]
  · change z.1 8 = -1
    rw [h.pure.a]
  · change z.1 9 = -5
    rw [h.pure.r]
  · change z.1 10 = 3
    rw [h.pure.s]

lemma pivot5 {k : ℝ} (hk : k^3 = alpha5) : 0 < pivot (shared5 k) := by
  have he : pivot (shared5 k) = 1 + (77/9)*lambda5 := by
    norm_num [pivot,shiftU,shiftSq,shared5,lambda5]
    unfold alpha5 at hk
    linear_combination (77/9*(-22267421887161851952353000651/3708766364302520781179208768)) * hk
  rw [he]
  norm_num [lambda5]

end
end StructureCompetition.Physical45.Radial
