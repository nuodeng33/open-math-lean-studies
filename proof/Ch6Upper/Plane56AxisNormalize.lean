module
public import Ch6Upper.Plane56AxisTranslate
public import Hist56.PhysicalChain

@[expose] public section

/-! Rescale a sphere target, make it monic and center it. The leading
coefficient can have either sign. Keep both parameters for inversion. -/
namespace Ch6Upper.Plane56.Axis
open Polynomial StructureCompetition.IsolatedGaps
open MF25.ChapterSix.HistoryJets MF25.ChapterSix.Quartic
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000

def scaledRows (x : BoundarySpace) (s : ℝ) : Fin 57 → ℝ :=
  fun i => x i / x 56 * s^(56-i.val)
def offset (x : BoundarySpace) (s : ℝ) : ℝ := -(scaledRows x s 55)/56
def straight (x : BoundarySpace) (s : ℝ) : ℝ[X] :=
  taylor (offset x s) (make (scaledRows x s))

theorem scaled_head {x : BoundarySpace} (h : x 56 ≠ 0) (s : ℝ) :
    scaledRows x s 56 = 1 := by norm_num [scaledRows,h]

theorem straight_cap (x : BoundarySpace) (s : ℝ) :
    (straight x s).natDegree ≤ 56 := by
  rw [straight,natDegree_taylor]
  exact make_height _

theorem straight_head {x : BoundarySpace} (h : x 56 ≠ 0) (s : ℝ) :
    normalized (straight x s) := by
  have d : (make (scaledRows x s)).natDegree ≤ 56 := make_height _
  obtain ⟨h₁,h₂⟩ := taylor_heads d (offset x s)
  have e : (make (scaledRows x s)).coeff 56 = 1 :=
    (make_get _ (56:Fin 57)).trans (scaled_head h s)
  refine ⟨h₁.trans e,?_⟩
  rw [straight,h₂,e,show (make (scaledRows x s)).coeff 55 = scaledRows x s 55 from
    make_get _ (55:Fin 57),offset]
  ring

theorem straight_undo (x : BoundarySpace) (s : ℝ) :
    taylor (-(offset x s)) (straight x s) = make (scaledRows x s) := by
  rw [straight,taylor_apply,taylor_apply,comp_assoc,add_comp,X_comp,C_comp,
    add_assoc,←map_add,neg_add_cancel,map_zero,add_zero,comp_X]

def large : ℝ := 2^150
def small : ℝ := 1/2^84
def compress (x : BoundarySpace) := Real.sqrt |x 56| / large

lemma large_pos : 0 < large := by norm_num [large]
lemma small_pos : 0 < small := by norm_num [small]

lemma compress_pos {x : BoundarySpace} (h : x 56 ≠ 0) : 0 < compress x :=
  div_pos (Real.sqrt_pos.mpr (abs_pos.mpr h)) large_pos

lemma compress_square (x : BoundarySpace) : compress x ^ 2 = |x 56| / large^2 := by
  rw [compress,div_pow,Real.sq_sqrt (abs_nonneg _)]

lemma compress_le {x : BoundarySpace} (h : |x 56| ≤ 1) : compress x ≤ 1 := by
  rw [compress,div_le_iff₀ large_pos,one_mul]
  exact (Real.sqrt_le_one.mpr h).trans (by norm_num [large])

theorem small_rows {x : BoundarySpace} (hx : ∀ i, |x i| ≤ 1)
    (h : x 56 ≠ 0) (h55 : |x 55| ≤ 2^66 * Real.sqrt |x 56|)
    (i : Fin 57) (hi : i.val < 56) :
    |scaledRows x (compress x) i| ≤ small := by
  have hs := compress_pos h
  have hu := abs_pos.mpr h
  rw [scaledRows,abs_mul,abs_div,abs_pow,abs_of_pos hs,div_mul_eq_mul_div,
      div_le_iff₀ hu]
  by_cases htop : i.val = 55
  · have ie : i = 55 := Fin.ext htop
    rw [htop,show 56-55 = 1 by decide,pow_one,ie]
    refine (mul_le_mul_of_nonneg_right h55 hs.le).trans ?_
    have he : 2^66 * Real.sqrt |x 56| * compress x = (2^66/large)*|x 56| := by
      calc
        _ = (2^66/large) * (Real.sqrt |x 56|)^2 := by unfold compress; ring
        _ = _ := by rw [Real.sq_sqrt hu.le]
    rw [he]
    exact mul_le_mul_of_nonneg_right (by norm_num [small,large]) hu.le
  · have le := compress_le (hx 56)
    have hpow : compress x ^ (56-i.val) ≤ compress x ^ 2 :=
      pow_le_pow_of_le_one hs.le le (by omega)
    refine (mul_le_mul (hx i) hpow (by positivity) zero_le_one).trans ?_
    rw [one_mul,compress_square,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [small,large]) hu.le

theorem offset_small {x : BoundarySpace} (hx : ∀ i, |x i| ≤ 1) (h : x 56 ≠ 0)
    (h55 : |x 55| ≤ 2^66 * Real.sqrt |x 56|) :
    |offset x (compress x)| ≤ small := by
  rw [offset,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 56)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (small_rows hx h h55 55 (by decide))

theorem centered_small {x : BoundarySpace} (hx : ∀ i, |x i| ≤ 1) (h : x 56 ≠ 0)
    (h55 : |x 55| ≤ 2^66 * Real.sqrt |x 56|) (i : Fin 57) (hi : i.val < 56) :
    |(straight x (compress x)).coeff i.val| ≤ 1 := by
  let q := make (scaledRows x (compress x))
  have he (k : Fin 57) : q.coeff k.val = scaledRows x (compress x) k := make_get _ k
  have cap : q.natDegree ≤ 56 := make_height _
  have hs : small ≤ 1 := by norm_num [small]
  have hq (k : Fin 57) : |q.coeff k.val| ≤ 1 := by
    rw [he]
    by_cases hk : k.val < 56
    · exact (small_rows hx h h55 _ hk).trans hs
    · have eq : k = 56 := Fin.ext (by omega)
      rw [eq,scaled_head h,abs_one]
  have ht := offset_small hx h h55
  have hb := change_bound cap (ht.trans hs) zero_le_one hq i.val
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ shiftCost*1 from
      mul_nonneg shiftCost_pos.le zero_le_one)
  have hi' : |q.coeff i.val| ≤ small := by rw [he]; exact small_rows hx h h55 i hi
  have htri (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa only [sub_zero] using abs_sub_le a b 0
  refine (htri _ (q.coeff i.val)).trans ?_
  exact (add_le_add (hb.trans hu) hi').trans (by norm_num [shiftCost,small])

theorem inside {x : BoundarySpace} (hx : ∀ i, |x i| ≤ 1) (h : x 56 ≠ 0)
    (h55 : |x 55| ≤ 2^66 * Real.sqrt |x 56|) :
    projectBase (straight x (compress x)) ∈ unitBox56 := by
  rw [mem_unitBox56]
  intro i
  have hh (j : ℕ) (hj : j < 56) : |(straight x (compress x)).coeff j| ≤ 1 :=
    centered_small hx h h55 ⟨j,by omega⟩ hj
  apply abs_le.mp
  change |if i.val=50 then (straight x (compress x)).coeff 3
    else (straight x (compress x)).coeff (i.val+5)| ≤ 1
  split_ifs <;> exact hh _ (by omega)

#print axioms straight_undo
#print axioms straight_head
#print axioms small_rows
#print axioms inside
end
end Ch6Upper.Plane56.Axis
