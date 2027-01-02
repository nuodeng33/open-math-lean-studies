module

public import LogRank.HelioBase
public import LogRank.JadeSuffix

/-! A simultaneous witness for every column of a slab selected in a prior prefix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Helio

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open scoped Classical
variable {Z I J X : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d n N i j l : ℕ} {u v : Coef Z d} {a b c : ℝ}

private def rightTensor (x : I → ℝ) : Matrix (I × I) I ℝ :=
  Matrix.of fun p k => if p.1 = k then x p.2 else 0

private theorem rightTensor_act (x y : I → ℝ) :
    rightTensor x *ᵥ y = Moment.tens y x := by
  ext ⟨i,j⟩
  simp [rightTensor,mulVec,dotProduct,Moment.tens,mul_comm]

private theorem compose_kernel (v z : Coef Z d) :
    kernel (down Z d *ᵥ (kernel v *ᵥ z)) =
      kernel v * (Sobolev.join Z d * rightTensor z) := by
  apply mulVec_injective
  funext y
  rw [← mulVec_mulVec,← mulVec_mulVec,rightTensor_act]
  have hd (z : Coef Z d) : down Z d *ᵥ up Z d *ᵥ z = z := by
    rw [mulVec_mulVec,Sobolev.right,one_mulVec]
  have hu (z : Coef Z d) : up Z d *ᵥ down Z d *ᵥ z = z := by
    rw [mulVec_mulVec,Sobolev.left,one_mulVec]
  simp only [kernel,Sobolev.join,← mulVec_mulVec,hd,hu,kron_tens,Jade.suffix]
  rfl

theorem direction_support (v : Coef Z d) (hj : j ≤ N) (w : Coef Z d)
    (hw : Arc.G v N j *ᵥ w = w) (hn : en w ≤ 1) :
    ∃ C : Op Z d, kernel v * C = kernel (down Z d *ᵥ w) ∧
      Cost C (8 * ((16:ℝ)^j)^2) := by
  obtain ⟨B,he,hb⟩ := Arc.G_origin v hj
  rw [amp_pow] at hb
  have hp : kernel v *ᵥ B *ᵥ w = w := by rw [mulVec_mulVec,he,hw]
  refine ⟨Sobolev.join Z d * rightTensor (B *ᵥ w),?_,?_⟩
  · rw [← compose_kernel,hp]
  intro y
  rw [← mulVec_mulVec,rightTensor_act]
  refine (join_cost (Moment.tens y (B *ᵥ w))).trans ?_
  rw [Square.en_pair,mul_assoc,mul_comm (en y)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((hb w).trans (mul_le_of_le_one_right (sq_nonneg _) hn)) (en_nn y)) (by norm_num)

theorem slab_cost {B : Fin n → Matrix I J ℝ}
    (hc : ∀ k, Cost (B k) b) (hb : 0 ≤ b) (c : ℝ) :
    Cost (Mica.slab B id c) ((n:ℝ) * c^2 * b) := by
  suffices h : Cost (Mica.slab B id c)ᵀ ((n:ℝ) * c^2 * b) by
    simpa only [transpose_transpose] using h.transp (by positivity)
  intro x
  rw [Mica.slab_sq]
  refine (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
    ((hc k).transp hb x) (sq_nonneg c))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem slab_support (v : Coef Z d) (hj : j ≤ N) (w : Fin n → Coef Z d)
    (hw : ∀ k, Arc.G v N j *ᵥ w k = w k) (hn : ∀ k, en (w k) ≤ 1) (c : ℝ) :
    ∃ C, kernel v * C = Mica.slab kernel (fun k => down Z d *ᵥ w k) c ∧
      Cost C (8 * (n:ℝ) * c^2 * ((16:ℝ)^j)^2) := by
  choose B he hb using fun k => direction_support v hj (w k) (hw k) (hn k)
  refine ⟨Mica.slab B id c,?_,(slab_cost hb (by positivity) c).weaken (le_of_eq (by ring))⟩
  ext i ⟨k,l⟩
  simp only [Matrix.mul_apply,Mica.slab,Matrix.of_apply,id_eq,← he,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end LogRank.Helio
