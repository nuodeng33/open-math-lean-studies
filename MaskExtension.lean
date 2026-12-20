module

public import MarginDecay
public import CoinLine

@[expose] public section

/-! The analytic extensions of the literal masks. The data type and weights
are arbitrary here; both the zero-diversity and mixed training supports use
the same extension. -/
noncomputable section
open MAIS.Smooth Set
namespace MAIS.CoinLine.Chamber
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

abbrev Pattern (m : ℕ) (ι : Type*) := Fin m → Finset ι
def actual (X : ι → Point) (S : Net m) : Pattern m ι :=
  fun j => O8PureMask.active (fun i => gate (S j).2 (X i))

variable (X : ι → Point) (Y W : ι → ℝ) (η : ℝ) (K : Pattern m ι)

def margin (i : ι) (S : Net m) : ℝ :=
  Y i * ∑ j, if i ∈ K j then (S j).1 * gate (S j).2 (X i) else 0

def action (i : ι) : Net m →L[ℝ] Net m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun S j => if i ∈ K j then
      (η * W i * Y i) • (gate (S j).2 (X i), (S j).1,
        (S j).1 * (X i).1, (S j).1 * (X i).2)
      else 0
    map_add' := by
      intro S T
      funext j
      by_cases h : i ∈ K j <;> simp [h,gate]
      ring_nf
      simp
    map_smul' := by
      intro c S
      funext j
      by_cases h : i ∈ K j <;> simp [h,gate]
      ring_nf
      simp }

def extension (S : Net m) : Net m :=
  batch (margin X Y K) (action X Y W η K) S

theorem analytic_row (j : Fin m) (S : Net m) :
    AnalyticAt ℝ (fun T : Net m => T j) S :=
  (ContinuousLinearMap.proj (φ := fun _ : Fin m => ℝ × Hidden) (R := ℝ) j).analyticAt S

theorem analytic_gate (j : Fin m) (x : Point) (S : Net m) :
    AnalyticAt ℝ (fun T : Net m => gate (T j).2 x) S := by
  have hu := analyticAt_snd.comp (analytic_row j S)
  have hv := analyticAt_snd.comp hu
  exact ((analyticAt_fst.comp hu).add
    ((analyticAt_fst.comp hv).mul analyticAt_const)).add
    ((analyticAt_snd.comp hv).mul analyticAt_const)

omit [Fintype ι] in
theorem margin_analytic (i : ι) : AnalyticOnNhd ℝ (margin X Y K i) univ := by
  intro S _
  unfold margin
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro j _
  by_cases h : i ∈ K j
  · simp only [if_pos h]
    exact (analyticAt_fst.comp (analytic_row j S)).mul (analytic_gate j (X i) S)
  · simp only [if_neg h]
    exact analyticAt_const

omit [Fintype ι] in
theorem margin_quad (i : ι) (t : ℝ) (S : Net m) :
    margin X Y K i (t • S) = t^2 * margin X Y K i S := by
  unfold margin
  rw [mul_left_comm (t^2), Finset.mul_sum _ _ (t^2)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ∈ K j <;> simp [h,gate]
  ring

def ray (m : ℕ) : Net m := fun _ => (1,0,-1,1)

omit [Fintype ι] in
theorem ray_margin (hs : ∀ i, 0 < Y i * ((X i).2 - (X i).1)) (i : ι) :
    action X Y W η K i = 0 ∨ 0 < margin X Y K i (ray m) := by
  by_cases h : ∃ j, i ∈ K j
  · obtain ⟨j,hj⟩ := h
    right
    unfold margin
    rw [Finset.mul_sum]
    have hs' : 0 < Y i * gate (ray m j).2 (X i) := by
      simpa only [ray,gate, neg_one_mul, one_mul, zero_add,sub_eq_neg_add] using hs i
    apply Finset.sum_pos' _ ⟨j,Finset.mem_univ _,?_⟩
    · intro k _
      split
      · exact (by simpa only [ray,one_mul] using hs'.le)
      · simp
    · simpa only [if_pos hj, ray, one_mul] using hs'
  · left
    ext S j <;> simp [action,show i ∉ K j from fun hj => h ⟨j,hj⟩]

theorem extension_analytic : AnalyticOnNhd ℝ (extension X Y W η K) univ :=
  batch_analytic (margin_analytic X Y K) _

theorem extension_regular (hs : ∀ i, 0 < Y i * ((X i).2 - (X i).1)) :
    ∃ z, (fderiv ℝ (extension X Y W η K) z).det ≠ 0 :=
  batch_regular (margin_analytic X Y K) (margin_quad X Y K) (ray_margin X Y W η K hs)

theorem margin_actual (S : Net m) (i : ι) :
    margin X Y (actual X S) i S = Y i * f S (X i) := by
  unfold margin f
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 < gate (S j).2 (X i)
  · simp [actual,O8PureMask.active,h,term,max_eq_left h.le]
  · simp [actual,O8PureMask.active,h,term,max_eq_right (not_lt.mp h)]

omit [Fintype ι] in
theorem action_apply (i : ι) (S : Net m) (j : Fin m) :
    action X Y W η K i S j = if i ∈ K j then
      (η * W i * Y i) • (gate (S j).2 (X i), (S j).1,
        (S j).1 * (X i).1, (S j).1 * (X i).2)
      else 0 := rfl

theorem extension_formula (S : Net m) (j : Fin m) :
    extension X Y W η K S j =
    let w := fun i => W i * residual (margin X Y K i S) * Y i
    ((S j).1 + η * ∑ i ∈ K j, w i * gate (S j).2 (X i),
     (S j).2.1 + η * (S j).1 * ∑ i ∈ K j, w i,
     (S j).2.2.1 + η * (S j).1 * ∑ i ∈ K j, w i * (X i).1,
     (S j).2.2.2 + η * (S j).1 * ∑ i ∈ K j, w i * (X i).2) := by
  simp only [extension,batch,Pi.add_apply, Finset.sum_apply,kick,Pi.smul_apply,action_apply,
    smul_ite,smul_zero,Finset.sum_ite_mem, Finset.univ_inter,Prod.smul_mk,
    smul_eq_mul,Finset.mul_sum]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum,Prod.snd_sum] <;>
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

#print axioms extension_regular
end MAIS.CoinLine.Chamber
