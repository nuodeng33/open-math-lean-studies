module

public import StructureCompetition.TranslatedMatrices.System

/-! A convergent right inverse on the leading degrees with one less power than the rank. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {W : Space n}

def blend (W : Space n) (c : Index W → ℝ) := ∑ i : Index W, c i • cardinal i

theorem blend_continuous (W : Space n) : Continuous (blend W) := by
  unfold blend
  fun_prop

lemma blend_zero (W : Space n) : blend W 0 = 0 := by simp [blend]

lemma blend_system (t : ℝ) (i : Index W) (c : Index W → ℝ) :
    normalized t i (blend W c) = (system W t *ᵥ c) i := by
  rw [normalized,blend,map_sum,sum_dotProduct,Finset.mul_sum,mulVec,dotProduct]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul,smul_dotProduct,smul_eq_mul,system,Matrix.of_apply,normalized]
  ring

theorem blend_lift {c : ℝ → Index W → ℝ} {a : Index W → ℝ} (hc : Tendsto c atTop (𝓝 a)) :
    Lift (finrank ℝ W-1) (fun t => stretch t (blend W (c t))) := by
  simp only [blend,map_sum,map_smul]
  exact Lift.sum _ (z := fun (i : Index W) t => c t i • stretch t (cardinal i))
    (fun i _ => (lift_poly (cardinal_mem i)).mul (tendsto_pi_nhds.mp hc i))

theorem right_inverse {r : ℝ → Index W → ℝ} {a : Index W → ℝ}
    (hr : Tendsto r atTop (𝓝 a)) :
    ∃ p : ℝ → Vec n, Tendsto p atTop (𝓝 (blend W a)) ∧
      Lift (finrank ℝ W-1) (fun t => stretch t (p t)) ∧
      ∀ᶠ t in atTop, ∀ i : Index W, normalized t i (p t) = r t i := by
  obtain ⟨c,hc,he⟩ := solve hr
  refine ⟨fun t => blend W (c t),(blend_continuous W).continuousAt.tendsto.comp hc,blend_lift hc,?_⟩
  filter_upwards [he] with t ht
  intro i
  rw [blend_system,ht]

lemma lift_match (W : Space n) (u : Vec n) :
    ∃ x : ℝ → Vec n, Lift (finrank ℝ W-1) x ∧ ∀ᶠ t in atTop, Perp W (x t - u) := by
  let r := fun (t : ℝ) (i : Index W) => (t^i.val.val)⁻¹ * (u ⬝ᵥ column i)
  let a := fun i : Index W => (0:ℝ)^i.val.val * (u ⬝ᵥ column i)
  have hh : Tendsto r atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [r,a,inv_pow] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow i.val.val).mul_const (u ⬝ᵥ column i)
  obtain ⟨p,_,hp,h⟩ := right_inverse hh
  refine ⟨_,hp,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t ht ht'
  apply perp_iff.mpr
  intro i
  rw [sub_dotProduct,sub_eq_zero]
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht'.ne')) (ht i)

end

end StructureCompetition.TranslatedMatrices
