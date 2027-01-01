import BridgeAdjust

namespace KSBridge

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]

section
variable [DecidableEq ι]

theorem update_prod (i : ι) (w : R) (a f : ι → R) :
    (∏ j, (if j=i then w else 1) * a j * f j) = w * ∏ j, a j * f j := by
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib]
  simp

theorem update_sum (i : ι) (k : R) (a f x y : ι → R) (g l h : κ → R) :
    (∑ j, ((if j=i then 1+k*(∑ m, l m*g m) else 1) * a j * x j + f j*y j)) +
    (∑ m, (h m-k*a i*x i*l m) * g m) =
    (∑ j, (a j*x j + f j*y j)) + ∑ m, h m*g m := by
  have one : ∀ j, (if j=i then 1+k*(∑ m, l m*g m) else 1) * a j * x j + f j*y j =
      (a j*x j + f j*y j) + if j=i then k*a i*x i*(∑ m, l m*g m) else 0 := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [ite_true]; ring
    · simp [hji]
  simp_rw [one, sub_mul, mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  ring

end

open IsLocalRing

variable [IsLocalRing R]

theorem ambient_update (i : ι) (c d x y t : ι → R) (g l h : κ → R) {b : R}
    (hc : ∀ j, IsUnit (c j)) (hd : ∀ j, IsUnit (d j))
    (hx : ∀ j, x j ∈ maximalIdeal R) (hy : ∀ j, y j ∈ maximalIdeal R)
    (hg : ∀ m, g m ∈ maximalIdeal R)
    (hb : IsUnit b)
    (e : b^2 - (∏ j, c j * d j) =
      (∑ j, t j * (c j*x j + d j*y j)) + ∑ m, l m*g m) :
    ∃ (a f : ι → R) (h' : κ → R) (z : R), IsUnit z ∧
        (∀ j, IsUnit (a j) ∧ IsUnit (f j)) ∧
        (∏ j, a j*f j) = z^2 ∧
        (∑ j, (a j*x j + f j*y j)) + (∑ m, h' m*g m) =
          (∑ j, (c j*x j + d j*y j)) + (∑ m, h m*g m) ∧
        (∀ j, ∃ w : R, a j*x j + f j*y j =
           c j*x j + d j*y j + w * (∑ m, l m*g m)) := by
  classical
  let D := ∑ m, l m*g m
  have he : b^2-D-(∏ j, c j*d j) = ∑ j, t j*(c j*x j + d j*y j) := by
    rw [sub_right_comm, e]
    exact add_sub_cancel_right _ _
  obtain ⟨a,f,ha,w,hw,hw'⟩ := adjust c d x y t hc hd hx hy he
  have hD : D ∈ maximalIdeal R :=
      (maximalIdeal R).sum_mem fun m _ => (maximalIdeal R).mul_mem_left _ (hg m)
  have hB : IsUnit (b^2-D) := by
    have hf : IsUnit ((b^2-D)*w^2) :=
      hw' ▸ (unit_prod _ (fun j => (ha j).1.mul (ha j).2.1))
    exact (IsUnit.mul_iff.mp hf).1
  obtain ⟨k, _, hk⟩ := unit_inverse hB
  have hs : IsUnit (1+k*D) := near_one _ ((maximalIdeal R).mul_mem_left k hD)
  refine ⟨fun j => (if j=i then 1+k*D else 1) * a j,
    f, fun m => h m-k*a i*x i*l m, b*w, hb.mul hw,?_,?_,?_,?_⟩
  · intro j
    refine ⟨IsUnit.mul ?_ (ha j).1, (ha j).2.1⟩
    split <;> first | exact hs | exact isUnit_one
  · rw [update_prod,hw']
    calc
      _ = ((b^2-D) + D * ((b^2-D)*k)) * w^2 := by ring
      _ = _ := by rw [hk]; ring
  · rw [update_sum]
    exact congrArg (· + ∑ m, h m*g m) (Finset.sum_congr rfl fun j _ => (ha j).2.2.1)
  · intro j
    by_cases hj : j=i
    · refine ⟨k*a j*x j,?_⟩
      simp only [hj, ite_true]
      rw [← (ha i).2.2.1]
      dsimp [D]; ring
    · exact ⟨0,by simpa [hj] using (ha j).2.2.1⟩

end KSBridge
