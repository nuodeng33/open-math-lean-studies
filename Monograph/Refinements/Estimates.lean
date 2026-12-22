module

public import MatrixCertificates.Degree32CubicModel

/-!
# Exact quantitative data for the two 33-coordinate certificates

The row and residual bounds are integer checks. This module converts them
into estimates on the actual real preconditioned map in the sup norm.
-/
@[expose] public section

namespace MultiplicationBudget.SharpCube
open MatrixCertificates.Dyadic Cubic32 Polynomial

structure Data where
  d : Box
  target : Fin 33 → ℤ
  r : Fin 33 → Fin 33 → ℤ
  fc : Fin 33 → I
  ji : RI 33
  eta : ℤ
  error : ℤ
  op : ℤ
  lip : ℤ
  move : ℤ

variable (D : Data)

noncomputable def R : RM 33 := fun i j => scaled (D.r i j)

def ri : RI 33 := fun i j => I.point (D.r i j)

def c : Fin 33 → I := fun i => D.fc i + -(I.point (D.target i))

noncomputable def base : V 33 := fun i => scaled (D.target i)

noncomputable def F (x : V 33) := chart (par D.d x)

noncomputable def update (y x : V 33) := x - lin (R D) (F D x - y)

def Cell (i : Fin 33) : Prop :=
  rowBound (errI (ri D) D.ji i) ≤ D.lip ∧
  (dotI (ri D i) (c D)).bound ≤ D.error ∧
  rowBound (ri D i) ≤ D.op

structure Valid : Prop where
  rad : 0 ≤ D.d.radius
  eta : 0 ≤ D.eta
  err : 0 ≤ D.error
  op : 0 ≤ D.op
  lip : 0 ≤ D.lip
  lip_lt : D.lip < scale
  step : D.error*scale + D.op*D.eta + D.lip*D.d.radius ≤ D.move*scale
  room : D.move < D.d.radius
  center : chartList (cp D.d) = List.ofFn D.fc
  columns : ∀ j, (chartList (inputJet D.d)).map (fun a => a.slope j) =
      List.ofFn (fun i : Fin 33 => D.ji i j)
  rows : ∀ i, Cell D i
  sharp : ∃ i, rowBound (ri D i) = D.op

lemma scaled_mono : Monotone scaled :=
  fun _ _ h => div_le_div_of_nonneg_right (Int.cast_le.mpr h) I.scale_pos.le

lemma scaled_nonneg {x : ℤ} (h : 0 ≤ x) : 0 ≤ scaled x :=
  div_nonneg (by exact_mod_cast h) I.scale_pos.le

lemma matrix_mem (i j : Fin 33) : (ri D i j).Mem (R D i j) := I.mem_point _

variable {D} (H : Valid D)
include H

lemma center_eq (i : Fin 33) : chart (cp D.d) i = D.fc i := by
  simp only [chart,H.center,List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some]

lemma jac_eq (i : Fin 33) : (chart (inputJet D.d) i).slope = D.ji i := by
  funext j
  have h := congrArg (fun l : List I => l[i.val]?.getD 0) (H.columns j)
  simp only [List.getElem?_map,List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some] at h
  unfold chart
  cases hx : (chartList (inputJet D.d))[i.val]? <;> simpa [hx] using! h

lemma secants (i : Fin 33) :
    Covers (domain D.d) (⟨(chart (inputJet D.d) i).val,D.ji i⟩ : Jet 33)
      (fun x => F D x i) := by
  have pack (z : Jet 33) : (⟨z.val,z.slope⟩ : Jet 33) = z := rfl
  rw [← jac_eq H,pack]
  unfold F
  exact system_cover D.d i

lemma residual_mem (i : Fin 33) : (c D i).Mem (F D 0 i - base D i) := by
  have h := system_center D.d i
  rw [center_eq H] at h
  exact h.add (I.mem_point _).neg

theorem err_bound :
    ‖lin (R D) (F D 0 - base D)‖ ≤ scaled D.error := by
  refine (pi_norm_le_iff_of_nonneg (scaled_nonneg H.err)).mpr ?_
  intro i
  rw [Real.norm_eq_abs,lin_apply]
  exact (dot_mem (matrix_mem D i) (residual_mem H)).abs_le.trans (scaled_mono (H.rows i).2.1)

theorem contraction (y x z : V 33) (hx : x ∈ domain D.d) (hz : z ∈ domain D.d) :
    dist (update D y x) (update D y z) ≤ scaled D.lip * dist x z := by
  refine (dist_pi_le_iff (mul_nonneg (scaled_nonneg H.lip) dist_nonneg)).mpr ?_
  intro i
  rw [Real.dist_eq]
  exact (change_bound (matrix_mem D) (secants H) x z y hx hz i).trans
    (mul_le_mul_of_nonneg_right (scaled_mono (H.rows i).1) dist_nonneg)

theorem center_perturbed (y : V 33) (hy : ∀ i, |base D i - y i| ≤ scaled D.eta) :
    ‖update D y 0‖ ≤ scaled D.error + scaled D.op * scaled D.eta := by
  rw [update,zero_sub,norm_neg]
  have hn := scaled_nonneg H.eta
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (scaled_nonneg H.err)
    (mul_nonneg (scaled_nonneg H.op) hn))).mpr ?_
  intro i
  rw [Real.norm_eq_abs]
  exact (center_bound (matrix_mem D) (F D 0) (base D) y (residual_mem H) hy hn i).trans
    (add_le_add (scaled_mono (H.rows i).2.1)
      (mul_le_mul_of_nonneg_right (scaled_mono (H.rows i).2.2) hn))

lemma step_bound :
    scaled D.lip * scaled D.d.radius + (scaled D.error + scaled D.op * scaled D.eta) ≤
      scaled D.move := by
  have hs := I.scale_pos
  have hh : (D.error:ℝ)*scale + D.op*(D.eta:ℝ) + D.lip*(D.d.radius:ℝ) ≤ D.move*(scale:ℝ) := by
    exact_mod_cast H.step
  unfold scaled
  field_simp
  linarith

theorem displacement (y x : V 33) (hy : ∀ i, |base D i-y i| ≤ scaled D.eta)
    (hx : x ∈ domain D.d) : ‖update D y x‖ ≤ scaled D.move := by
  have hr := scaled_nonneg H.rad
  have hz : (0 : V 33) ∈ domain D.d := fun i => by simpa using hr
  have hdx : dist x 0 ≤ scaled D.d.radius := by
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hr).mpr (fun i => by rw [Real.norm_eq_abs]; exact hx i)
  calc
    _ ≤ dist (update D y x) (update D y 0) + ‖update D y 0‖ := by
      simpa only [dist_zero_right] using dist_triangle (update D y x) (update D y 0) 0
    _ ≤ _ := (add_le_add ((contraction H y x 0 hx hz).trans
      (mul_le_mul_of_nonneg_left hdx (scaled_nonneg H.lip))) (center_perturbed H y hy)).trans
      (step_bound H)

theorem covers (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (h : ∀ i : Fin 33, |base D i - p.coeff i.val| ≤ scaled D.eta) :
    Computes (inputs ℝ) 6 p := by
  have room := H.step.trans (mul_le_mul_of_nonneg_right H.room.le (by norm_num [scale]))
  exact covers_raw_of_bounds D.d D.target D.eta D.error D.op D.lip D.r D.fc D.ji
    H.rad H.eta H.err H.op H.lip H.lip_lt room (center_eq H) (jac_eq H)
    (fun i => (H.rows i).1) (fun i => (H.rows i).2.1) (fun i => (H.rows i).2.2) p hd h

theorem preconditioner_injective : Function.Injective (lin (R D)) := by
  have hz : (0 : V 33) ∈ domain D.d :=
    fun _ => by simpa using scaled_nonneg H.rad
  choose S hs _ using fun i => (secants H i).secant 0 hz 0 hz
  have hlt : scaled D.lip < 1 := by
    rw [scaled,div_lt_one I.scale_pos]
    exact_mod_cast H.lip_lt
  exact injective_of_error (S := show RM 33 from S) (matrix_mem D) hs hlt
    (scaled_nonneg H.lip) (fun i => scaled_mono (H.rows i).1)

/-- The induced sup norm is attained by the signs of a maximizing row. -/
theorem exact_norm :
    ‖(lin (R D)).toContinuousLinearMap‖ = scaled D.op := by
  let T := (lin (R D)).toContinuousLinearMap
  have hn := scaled_nonneg H.op
  refine le_antisymm (T.opNorm_le_bound hn ?_) ?_
  · intro x
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hn (norm_nonneg x))).mpr ?_
    intro i
    rw [Real.norm_eq_abs]
    have hx (j : Fin 33) : |x j| ≤ ‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm x j
    exact (dot_abs_bound (matrix_mem D i) hx (norm_nonneg x)).trans
      (mul_le_mul_of_nonneg_right (scaled_mono (H.rows i).2.2) (norm_nonneg x))
  · obtain ⟨i,hi⟩ := H.sharp
    let v : V 33 := fun j => if 0 ≤ R D i j then 1 else -1
    have hv : ‖v‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      unfold v
      split <;> simp
    have he : T v i = scaled D.op := by
      change (∑ j, R D i j * v j) = _
      rw [← hi,scaled,rowBound,List.sum_ofFn,Int.cast_sum,Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hh : R D i j * v j = |R D i j| := by
        unfold v
        split
        next h => rw [mul_one,abs_of_nonneg h]
        next h => rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]
      rw [hh]
      simp only [R,ri,scaled,I.bound,I.point,max_self,Int.cast_abs,abs_div,abs_of_pos I.scale_pos]
    have hi' := norm_le_pi_norm (T v) i
    rw [Real.norm_eq_abs,he,abs_of_nonneg hn] at hi'
    exact hi'.trans ((T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))

end MultiplicationBudget.SharpCube
