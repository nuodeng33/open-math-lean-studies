module

public import RankCompetition.NR01.TransferHereditary
public import RankCompetition.NR01.TransferSymbols

/-! Normalize each ray at a chosen vertex by its single-coordinate
endpoint. Baseline choices are retained as zero displacement rays. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r} {S : Finset (Finset (Fin r))}

namespace SimplexBlocks

variable (hs : SimplexBlocks p S) (x : LiftVertices p)

def origin (i : Fin r) := (hs.missing x (hs.owner_mem i)).choose

lemma origin_mem (i : Fin r) : hs.origin x i ∈ hs.owner i :=
  (hs.missing x (hs.owner_mem i)).choose_spec.1

lemma origin_ne (i : Fin r) : hs.origin x i ∉ act p x :=
  (hs.missing x (hs.owner_mem i)).choose_spec.2

lemma origin_eq {i j : Fin r} (h : hs.owner i = hs.owner j) :
    hs.origin x i = hs.origin x j := by
  by_contra hne
  have hm : hs.origin x i ∈ hs.owner j := h ▸ hs.origin_mem x i
  exact hs.origin_ne x i (hs.other_active x (hs.owner_mem j) (hs.origin_mem x j)
    (hs.origin_ne x j) hm hne)

def endpoint (i : Fin r) : LiftVertices p :=
  if h : i ∈ act p x then (hs.single x ⟨i,h⟩).choose else x

lemma endpoint_diff {i} (h : i ∈ act p x) :
    act p x \ act p (hs.endpoint x i) = {i} := by
  rw [endpoint,dite_eq_left h]
  exact (hs.single x ⟨i,h⟩).choose_spec

lemma endpoint_pos (i : Fin r) : 0 < (hs.endpoint x i).val i := by
  apply ((hs.endpoint x i).property.1.2 i).lt_of_ne
  intro e
  by_cases hi : i ∈ act p x
  · have he : i ∈ act p x \ act p (hs.endpoint x i) := by rw [hs.endpoint_diff x hi];simp
    exact (mem_sdiff.mp he).2 (mem_active.mpr e.symm)
  rw [endpoint,dite_eq_right hi] at e
  exact hi (mem_active.mpr e.symm)

lemma endpoint_keeps {i j} (hi : i ∈ act p x) (hne : i ≠ j) :
    i ∈ act p (hs.endpoint x j) := by
  by_cases hj : j ∈ act p x
  · by_contra e
    have ht : i ∈ act p x \ act p (hs.endpoint x j) := mem_sdiff.mpr ⟨hi,e⟩
    rw [hs.endpoint_diff x hj,mem_singleton] at ht
    exact hne ht
  rw [endpoint,dite_eq_right hj]
  exact hi

lemma endpoint_unit (hu : UnitStar p x) (i) : deficit p (hs.endpoint x i) = 0 := by
  apply hu
  by_cases hi : i ∈ act p x
  · rw [hs.endpoint_diff x hi];simp
  rw [endpoint,dite_eq_right hi];simp

def rayWeight (y : LiftVertices p) (i : Fin r) := y.val i / (hs.endpoint x i).val i

lemma weight_nonneg (y : LiftVertices p) (i) : 0 ≤ hs.rayWeight x y i :=
  div_nonneg (y.property.1.2 i) (hs.endpoint_pos x i).le

lemma weight_ne (y : LiftVertices p) (i) : hs.rayWeight x y i ≠ 0 ↔ i ∉ act p y := by
  rw [rayWeight,ne_eq,div_eq_zero_iff]
  simp [act,(hs.endpoint_pos x i).ne']

lemma expansion (y : LiftVertices p) :
    y.val - x.val = ∑ i, hs.rayWeight x y i • ((hs.endpoint x i).val - x.val) := by
  apply sub_eq_zero.mp
  apply x.property.2
  · exact p.dir.sub_mem (diff_mem y.property.1.1 x.property.1.1)
      (p.dir.sum_mem (fun i _ => p.dir.smul_mem _
        (diff_mem (hs.endpoint x i).property.1.1 x.property.1.1)))
  intro k hk
  rw [Pi.sub_apply,Pi.sub_apply,Finset.sum_apply,mem_active.mp hk,sub_zero]
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mem_active.mp hk,sub_zero,rayWeight,
      div_mul_cancel₀ _ (hs.endpoint_pos x k).ne',sub_self]
  intro i _ hi
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mem_active.mp hk,
    mem_active.mp (hs.endpoint_keeps x hk hi.symm),sub_zero,mul_zero]

def rate (i j : Fin r) :=
  (x.val (hs.origin x i) - (hs.endpoint x j).val (hs.origin x i)) / x.val (hs.origin x i)

lemma rate_eq {i j} (h : hs.owner i = hs.owner j) (k) :
    hs.rate x i k = hs.rate x j k := by
  rw [rate,rate,hs.origin_eq x h]

lemma rate_zero (i) {j} (hj : j ∉ act p x) : hs.rate x i j = 0 := by
  rw [rate,endpoint,dite_eq_right hj,sub_self,zero_div]

lemma rate_value (y : LiftVertices p) (i) :
    ∑ j, hs.rate x i j * hs.rayWeight x y j =
      (x.val (hs.origin x i) - y.val (hs.origin x i)) / x.val (hs.origin x i) := by
  let k := hs.origin x i
  have hu := congrFun (hs.expansion x y) k
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hu
  change _ = (x.val k - y.val k) / x.val k
  rw [← neg_sub,hu,← sum_neg_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  unfold rate k
  ring

lemma rate_one (y : LiftVertices p) {i} (hi : i ∈ act p x) (hy : hs.rayWeight x y i ≠ 0) :
    ∑ j, hs.rate x i j * hs.rayWeight x y j = 1 := by
  have hne : hs.origin x i ≠ i := fun h => hs.origin_ne x i (h.symm ▸ hi)
  have h₀ := (hs.weight_ne x y i).mp hy
  have hz := hs.other_active y (hs.owner_mem i) (hs.mem_owner i) h₀ (hs.origin_mem x i) hne
  have hpos : x.val (hs.origin x i) ≠ 0 := fun h => hs.origin_ne x i (mem_active.mpr h)
  rw [hs.rate_value,mem_active.mp hz,sub_zero,div_self hpos]

end SimplexBlocks
end RankCompetition.NR01.Transfer
