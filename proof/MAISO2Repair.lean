module

public import MAISO2Compatibility
public import MAISO2Denom

@[expose] public section

/-! Lipschitz variation in the task, and the exact repair weight
turning any grid-admissible policy into a full rational-task policy. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}

theorem gap_lip {a b p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (max 0 a-p*a)-(max 0 b-p*b) ≤ |a-b| := by
  rw [show max 0 a - p*a - (max 0 b - p*b) =
      max 0 a - max 0 b - p*(a-b) by ring]
  rcases le_total a b with h|h
  · have hh := mul_le_mul_of_nonpos_right hp.2 (sub_nonpos.mpr h)
    linarith [show max (0:ℝ) a ≤ max 0 b from max_le_max le_rfl h,neg_le_abs (a-b)]
  · have hh := mul_nonneg hp.1 (sub_nonneg.mpr h)
    have hk : max 0 a ≤ max 0 b + (a-b) := max_le
      (by linarith [le_max_left (0:ℝ) b]) (by linarith [le_max_right (0:ℝ) b])
    linarith [le_abs_self (a-b)]

def normalized (N : Family K) (A : MatrixData K P W) :=
  ∀ i, ∀ x ∈ N i, ∀ b j, (∑ w, |A i x b j w|) ≤ 1

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype B] in
theorem task_lip (ha : normalized N A) (i : G) {x : Table (K i)} (hx : x ∈ N i)
    (b : B) (p q : P → ℝ) {z : W b → ℝ} (hz : z ∈ cube (W b)) :
    r (advantage A b p i x) z - r (advantage A b q i x) z ≤ ∑ j, |p j-q j| := by
  unfold r
  rw [←Finset.sum_sub_distrib]
  let M := fun w j => |p j-q j| * |A i x b j w|
  refine le_trans (b:=∑ w, ∑ j, M w j) (Finset.sum_le_sum ?_) ?_
  · intro w _
    have hw : z w ∈ Icc (0:ℝ) 1 := ⟨hz.1 w,hz.2 w⟩
    apply le_trans (gap_lip hw)
    unfold advantage
    rw [← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [←sub_mul,abs_mul])
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    unfold M
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (abs_nonneg _) (ha i x hx b j)

def blend {D : Type} (α : ℝ) (z v : D → ℝ) := (1-α) • z+α • best v

theorem blend_mem {D : Type} {α : ℝ} (h : α ∈ Icc (0:ℝ) 1) {z : D → ℝ}
    (hz : z ∈ cube D) (v : D → ℝ) : blend α z v ∈ cube D :=
  (convex_Icc 0 1 : Convex ℝ (cube D)) hz (best_mem v) (sub_nonneg.mpr h.2) h.1
    (by ring)

theorem blend_gap {D : Type} {α : ℝ} (h : 0 ≤ α) {z : D → ℝ} (hz : z ∈ cube D)
    (v : D → ℝ) (w : D) : |z w - blend α z v w| ≤ α := by
  have h₁ : z w ∈ Icc (0:ℝ) 1 := ⟨hz.1 w,hz.2 w⟩
  have h₂ : best v w ∈ Icc (0:ℝ) 1 := ⟨(best_mem v).1 w,(best_mem v).2 w⟩
  rw [show z w - blend α z v w = α * (z w-best v w) by
      simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring,
      abs_mul,abs_of_nonneg h]
  exact mul_le_of_le_one_right h (by
    rw [abs_le]; constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2])

def repair (δ h : ℝ) := h/(δ+h)

theorem repair_unit (hd : 0 < δ) {h : ℝ} (hh : 0 ≤ h) : repair δ h ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hh (by linarith), (div_le_one (by linarith : 0 < δ+h)).mpr (by linarith)⟩

theorem repaired {D : Type} [Fintype D] {v z : D → ℝ} (hd : 0 < δ)
    {h : ℝ} (hh : 0 ≤ h) (hz : r v z ≤ δ+h) :
    r v (blend (repair δ h) z v) ≤ δ := by
  rw [blend,r_affine _ _ _ (by ring),r_eq v (best v),base_best,sub_self,mul_zero,add_zero]
  apply le_trans (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr (repair_unit hd hh).2))
  rw [repair,sub_mul,div_mul_cancel₀ _ (by linarith : δ+h ≠ 0)]
  linarith

#print axioms task_lip
#print axioms repaired

end
end MAIS.O2.Radius
