import StructureCompetition.Transition45.Transition
import StructureCompetition.Physical45.Limit
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-! The actual scalar crossing, the four moving coefficients and the
projections back onto them. All parameters of the ordinary centre are free. -/
namespace MF25.Crossing44
open StructureCompetition Physical45 Transition45 Polynomial IsolatedGaps
open Filter Topology
open scoped Polynomial Asymptotics
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

def lowIndex (j : Fin 4) : Fin 10 := ⟨j.val,by omega⟩
def init4 (w : Cubic) : Transition45.Shape := fun i => w (lowIndex i)
def along0 (w : Cubic) : Along := (0,(active_split (nil w)).1)

def low : Transition45.Shape →L[ℝ] Cubic :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun x i => if h : i.val < 4 then x ⟨i.val,h⟩ else 0
    map_add' := by intro a b; funext i; simp only [Pi.add_apply]; split <;> simp
    map_smul' := by intro a b; funext i; simp only [Pi.smul_apply]; split <;> simp
  } : Transition45.Shape →ₗ[ℝ] Cubic)

def layer (w : Cubic) (x : Transition45.Shape) : Cubic := w + low (x-init4 w)

theorem low_apply (x : Transition45.Shape) (i : Fin 10) :
    low x i = if h : i.val < 4 then x ⟨i.val,h⟩ else 0 := rfl

theorem layer_low (w : Cubic) (x : Transition45.Shape) : init4 (layer w x) = x := by
  funext i
  simp [layer,init4,low_apply,lowIndex,i.isLt]

theorem layer_high (w : Cubic) (x : Transition45.Shape) {i : Fin 10} (h : 4 ≤ i.val) :
    layer w x i = w i := by simp [layer,low_apply,not_lt.mpr h]

theorem layer_initial (w : Cubic) : layer w (init4 w) = w := by simp [layer]

theorem rate (w : Cubic) (f : ℝ → Transition45.Shape)
    (h : (fun τ => f τ - init4 w) =O[𝓝 (0:ℝ)] (fun τ => τ^2)) :
    (fun τ => layer w (f τ)-w) =O[𝓝 (0:ℝ)] (fun τ => τ^2) := by
  simpa only [layer,add_sub_cancel_left] using (low.isBigO_comp _ _).trans h

def layerPoly (y : Center) (w : Cubic) : ℝ[X] := ∑ i : Fin 10, C (w i) * y.t^i.val
def ordinaryCross (y : Center) (τ : ℝ) (w : Cubic) : ℝ[X] :=
  y.origin + (τ^3) • make (y.put w)
def crossCoeff (y : Center) (τ : ℝ) (w : Cubic) : Ambient :=
  IsolatedGaps.coordinates 45 y.origin + (τ^3) • y.put w
def edge (y : Center) (τ : ℝ) (w : Cubic) (x : Transition45.Shape) : Ambient :=
  crossCoeff y τ (layer w x)

theorem cross_expression (y : Center) (τ : ℝ) (w : Cubic) :
    ordinaryCross y τ w = y.origin + C (τ^3)*X^3*layerPoly y w := by
  rw [ordinaryCross,y.put_make,layerPoly,Finset.mul_sum,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Center.lift,smul_eq_C_mul,smul_eq_C_mul]
  ring

theorem cross_top (y : Center) (τ : ℝ) (w : Cubic) : (ordinaryCross y τ w).natDegree = 44 := by
  have bd : (make (y.put w)).natDegree ≤ 39 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_cases he : j < 45
    · rw [make_get _ (⟨j,he⟩ : Fin 45)]
      exact y.put_high _ _ hj
    exact make_high _ (by omega)
  have lt : ((τ^3) • make (y.put w)).natDegree < y.origin.natDegree := by
    rw [y.origin_top.1]
    exact (natDegree_smul_le _ _).trans_lt (bd.trans_lt (by decide))
  exact (natDegree_add_eq_left_of_natDegree_lt lt).trans y.origin_top.1

theorem cross_coefficients (y : Center) (τ : ℝ) (w : Cubic) :
    IsolatedGaps.coordinates 45 (ordinaryCross y τ w) = crossCoeff y τ w := by
  funext i
  change (ordinaryCross y τ w).coeff i.val = y.origin.coeff i.val + τ^3 * y.put w i
  rw [ordinaryCross,coeff_add,smul_eq_C_mul,coeff_C_mul,make_get]

theorem make_cross (y : Center) (τ : ℝ) (w : Cubic) :
    make (crossCoeff y τ w) = ordinaryCross y τ w := by
  rw [← cross_coefficients]
  exact make_inv (by rw [cross_top]; decide)

theorem low_single (i : Fin 4) (d : ℝ) :
    low (Pi.single i d) = Pi.single (lowIndex i) d := by
  funext j
  rw [low_apply,Pi.single_apply]
  split
  · simp [Pi.single_apply,lowIndex,Fin.ext_iff]
  rename_i h
  exact (ite_eq_right (show j ≠ lowIndex i by intro he; subst j; exact h i.isLt)).symm

theorem four_true_directions (y : Center) (w : Cubic) (τ : ℝ)
    (x : Transition45.Shape) (i : Fin 4) (d : ℝ) :
    crossCoeff y τ (layer w (x+Pi.single i d))-crossCoeff y τ (layer w x) =
      (τ^3*d) • IsolatedGaps.coordinates 45 (X^3*y.t^i.val) := by
  have hx : layer w (x+Pi.single i d) = layer w x + Pi.single (lowIndex i) d := by
    rw [layer,layer,add_sub_right_comm,map_add,low_single,add_assoc]
  have plus : y.put (layer w x + Pi.single (lowIndex i) d) =
      y.put (layer w x) + d • y.branch (lowIndex i) := by
    simp [Center.put,add_smul,Finset.sum_add_distrib,Pi.single_apply,ite_smul]
  rw [hx,crossCoeff,crossCoeff,plus,smul_add,← add_assoc,add_sub_cancel_left,smul_smul]
  rw [mul_comm (X^3)]
  rfl

theorem cross_tendsto (y : Center) {w : Cubic} {f : ℝ → Transition45.Shape}
    (h : ContinuousAt f 0) :
    Tendsto (fun τ => edge y τ w (f τ)) (𝓝 (0:ℝ))
      (𝓝 (IsolatedGaps.coordinates 45 y.origin)) := by
  have hp : Continuous (fun a : Cubic => y.put a) := by unfold Center.put; fun_prop
  have hl : ContinuousAt (fun τ => layer w (f τ)) 0 :=
    continuousAt_const.add (low.continuous.continuousAt.comp (h.sub continuousAt_const))
  have ht : ContinuousAt (fun τ => edge y τ w (f τ)) 0 :=
    continuousAt_const.add ((continuousAt_id.pow 3).smul (hp.continuousAt.comp hl))
  simpa only [ContinuousAt,edge,crossCoeff,zero_pow (by decide : 3 ≠ 0),zero_smul,add_zero] using ht

#print axioms rate
#print axioms cross_expression
#print axioms cross_top
#print axioms cross_coefficients
#print axioms make_cross
#print axioms four_true_directions
#print axioms cross_tendsto
end
end MF25.Crossing44
