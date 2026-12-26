module

public import RankCompetition.NR01.TransferPolar

/-! Coordinates at a simple vertex. A ray keeps the other active
labels and stops when a chosen positive coordinate vanishes.
No relation between choices away from the base is imposed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n]

structure LocalRays (p : Pair n r) (x : LiftVertices p) where
  next : Fin r → LiftVertices p
  drop : Fin r → Fin r
  rise : ∀ i, 0 < (next i).val i
  inactive : ∀ i, x.val i ≠ 0 → next i = x
  keeps : ∀ i j, x.val j = 0 → j ≠ i → (next i).val j = 0
  starts : ∀ i, 0 < x.val (drop i)
  ends : ∀ i, x.val i = 0 → (next i).val (drop i) = 0

namespace LocalRays

variable {p : Pair n r} {x : LiftVertices p} (R : LocalRays p x)

def scale (i : Fin r) := (R.next i).val i
def weight (y : LiftVertices p) (i : Fin r) := y.val i / R.scale i

lemma scale_pos (i : Fin r) : 0 < R.scale i := R.rise i

lemma weight_nonneg (y : LiftVertices p) (i) : 0 ≤ R.weight y i :=
  div_nonneg (y.property.1.2 i) (R.scale_pos i).le

lemma expansion (y : LiftVertices p) :
    y.val - x.val = ∑ i, R.weight y i • ((R.next i).val - x.val) := by
  apply sub_eq_zero.mp
  apply x.property.2
  · exact p.dir.sub_mem (diff_mem y.property.1.1 x.property.1.1)
      (p.dir.sum_mem (fun i _ => p.dir.smul_mem _
        (diff_mem (R.next i).property.1.1 x.property.1.1)))
  intro k hk
  rw [Pi.sub_apply,Pi.sub_apply,Finset.sum_apply,mem_active.mp hk,sub_zero]
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mem_active.mp hk,sub_zero,weight,scale,
      div_mul_cancel₀ _ (R.rise k).ne',sub_self]
  intro i _ hi
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mem_active.mp hk,
    R.keeps i k (mem_active.mp hk) hi.symm,sub_zero,mul_zero]

def a (i) := coordA p x (R.next i)
def b (i) := coordB p x (R.next i)
def rate (i j : Fin r) := (x.val (R.drop i) - (R.next j).val (R.drop i)) / x.val (R.drop i)

lemma sum_a (y : LiftVertices p) : ∑ i, R.a i * R.weight y i = coordA p x y := by
  rw [coordA,R.expansion y,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl

lemma sum_b (y : LiftVertices p) : ∑ i, R.b i * R.weight y i = coordB p x y := by
  rw [coordB,R.expansion y,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl

lemma sum_rate (y : LiftVertices p) (i) :
    ∑ j, R.rate i j * R.weight y j =
      (x.val (R.drop i) - y.val (R.drop i)) / x.val (R.drop i) := by
  have hu := congrFun (R.expansion y) (R.drop i)
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hu
  rw [← neg_sub,hu,← sum_neg_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  unfold rate
  ring

def massRow (i j : Fin r) := R.rate i j / R.scale j +
  (if R.drop i = j then (x.val (R.drop i))⁻¹ else 0)

lemma mass_one (y : LiftVertices p) (i) : ∑ j, R.massRow i j * y.val j = 1 := by
  have he (j) : R.rate i j / R.scale j * y.val j = R.rate i j * R.weight y j := by
    unfold weight
    ring
  simp only [massRow,add_mul,he,sum_add_distrib,ite_mul,zero_mul]
  rw [R.sum_rate]
  simp
  have := R.starts i
  field_simp
  ring

end LocalRays
end RankCompetition.NR01.Transfer
