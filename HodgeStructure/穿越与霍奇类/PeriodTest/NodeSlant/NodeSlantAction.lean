import NodeSlantShear

namespace NodeSlant
noncomputable section

open Polynomial Function

variable {g r : ℕ}

def tag (u v : Letter g) : ℚ := if u = v then 1 else 0

def entry (i j : Fin g) (t : ℚ) (u v : Letter g) : ℚ :=
  tag u v + t * ((if u = e i then tag (f j) v else 0) +
                 (if u = e j then tag (f i) v else 0))

def coefficient (i j : Fin g) (t : ℚ) (w v : Word g r) (as : List (Fin r)) : ℚ :=
  ∏ b, if b ∈ as then entry i j t (w b) (v b) else tag (w b) (v b)

theorem coefficient_nil (i j : Fin g) (t : ℚ) (w v : Word g r) :
    coefficient i j t w v [] = if w = v then 1 else 0 := by
  by_cases h : w = v
  · simp [coefficient, h, tag]
  · obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp [tag, hb]

theorem act_nil (i j : Fin g) (t : ℚ) (w : Word g r) (x : Tensor g r) :
    eval t (layers x i j [] w) = ∑ v, coefficient i j t w v [] * x v := by
  simp [layers, coefficient_nil, ite_mul]

theorem coefficient_step (i j : Fin g) (t : ℚ) (w v : Word g r)
    (as : List (Fin r)) (a : Fin r) (ha : a ∉ as) :
    coefficient i j t w v (a :: as) = coefficient i j t w v as + t *
      ((if w a = e i then coefficient i j t (update w a (f j)) v as else 0) +
       (if w a = e j then coefficient i j t (update w a (f i)) v as else 0)) := by
  let P := ∏ b ∈ Finset.univ.erase a,
    if b ∈ as then entry i j t (w b) (v b) else tag (w b) (v b)
  have hh (u : Letter g) : coefficient i j t (update w a u) v as = tag u (v a) * P := by
    rw [coefficient, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [ha, ite_false, update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro b hb
    simp only [update_of_ne (Finset.mem_erase.mp hb).1]
  have h1 : coefficient i j t w v as = tag (w a) (v a) * P := by
    simpa using hh (w a)
  have h2 : coefficient i j t w v (a::as) = entry i j t (w a) (v a) * P := by
    rw [coefficient, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [List.mem_cons, true_or, ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro b hb
    simp only [(Finset.mem_erase.mp hb).1, false_or]
  rw [h1, h2, hh, hh]
  simp [entry, add_mul, mul_assoc, ite_mul]


theorem eval_action (x : Tensor g r) (i j : Fin g) (t : ℚ) (as : List (Fin r))
    (ha : as.Nodup) (w : Word g r) :
    eval t (layers x i j as w) = ∑ v, coefficient i j t w v as * x v := by
  induction as generalizing w with
  | nil => exact act_nil _ _ _ _ _
  | cons a as ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp ha
    simp only [layers, eval_add, eval_mul, eval_X]
    simp_rw [coefficient_step i j t w _ as a hna]
    simp only [pRow, apply_ite (Polynomial.eval t), ih hnd, eval_zero,
      add_mul, mul_assoc, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum]

def act (x : Tensor g r) (i j : Fin g) (t : ℚ) (w : Word g r) : ℚ :=
  ∑ v, (∏ b, entry i j t (w b) (v b)) * x v

theorem shear_eval (x : Tensor g r) (i j : Fin g) (t : ℚ) :
    evalAt (shear x i j) t = act x i j t := by
  funext w
  have nd : (List.ofFn (id : Fin r → Fin r)).Nodup :=
    List.nodup_ofFn_ofInjective Function.injective_id
  unfold evalAt shear act
  rw [eval_action x i j t _ nd]
  simp [coefficient, List.mem_ofFn]

end
end NodeSlant
