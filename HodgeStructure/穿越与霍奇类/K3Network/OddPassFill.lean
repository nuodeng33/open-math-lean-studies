import OddPassRecover

namespace KSOdd

variable {R ι : Type*} [CommRing R]

theorem shift_unit {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {u h : R} (hu : IsUnit u) (hh : h ∈ I) : IsUnit (u + h) := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  have hm : One I (1 + h*v) := by
    unfold One
    rw [add_sub_cancel_left]
    exact I.mul_mem_right _ hh
  rw [show u+h = u*(1+h*v) by rw [mul_add,mul_one,mul_left_comm,hv,mul_one]]
  exact hu.mul (scale hi hm)

theorem step {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {a b u : R} (hu : IsUnit u) (ha : a ∈ I) (hb : b ∈ I) (h : R) :
    ∃ c d : R, One I c ∧ One I d ∧ c*a + d*b = a+b ∧
      u*(c*d)=(u+h*(a+b))*d^2 := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp
    (shift_unit hi hu (I.mul_mem_left h ha))
  refine ⟨1+(h*v)*b,1-(h*v)*a,?_,?_,by ring,?_⟩
  · unfold One
    rw [add_sub_cancel_left]
    exact I.mul_mem_left _ hb
  · unfold One
    rw [show 1 - h*v*a - 1 = -(h*v*a) by ring]
    exact I.neg_mem (I.mul_mem_left _ ha)
  have h₁ : 1-h*v*a=u*v := by calc
    _ = (u+h*a)*v-h*v*a := by rw [hv]
    _ = u*v := by ring
  have h₂ : 1+h*v*b=(u+h*(a+b))*v := by calc
    _ = (u+h*a)*v+h*v*b := by rw [hv]
    _ = _ := by ring
  rw [h₁,h₂]
  ring

theorem fill {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {a b : ι → R} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (l : ι → R) (s : Finset ι) {u : R} (hu : IsUnit u) :
    ∃ c d : ι → R, (∀ i ∈ s, One I (c i) ∧ One I (d i) ∧
        c i*a i + d i*b i = a i + b i) ∧
      u * (∏ i ∈ s, c i*d i) =
          (u + ∑ i ∈ s, l i*(a i+b i)) * (∏ i ∈ s, d i)^2 := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => exact ⟨fun _ => 1,fun _ => 1,by simp⟩
  | @insert i s hi' ih =>
    obtain ⟨x,y,hx,hy,he,hu'⟩ := step hi hu (ha i) (hb i) (l i)
    obtain ⟨c,d,hcd,hprod⟩ := ih
      (shift_unit hi hu (I.mul_mem_left (l i) (I.add_mem (ha i) (hb i))))
    let C := Function.update c i x
    let D := Function.update d i y
    have hx0 : C i = x := Function.update_self _ _ _
    have hy0 : D i = y := Function.update_self _ _ _
    have hst : ∀ j ∈ s, C j = c j ∧ D j = d j := by
      intro j hj
      have hne : j ≠ i := by intro hij; subst j; exact hi' hj
      simp [C,D,hne]
    refine ⟨C,D,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with h|h
      · rw [h,hx0,hy0]
        exact ⟨hx,hy,he⟩
      rw [(hst _ h).1,(hst _ h).2]
      exact hcd _ h
    have hc' : (∏ j ∈ s,C j*D j) = ∏ j ∈ s,c j*d j :=
      Finset.prod_congr rfl fun j hj => by rw [(hst _ hj).1,(hst _ hj).2]
    have hd' : (∏ j ∈ s,D j) = ∏ j ∈ s,d j :=
      Finset.prod_congr rfl fun j hj => (hst j hj).2
    rw [Finset.prod_insert hi',Finset.sum_insert hi',Finset.prod_insert hi',
        hc',hd',hx0,hy0,← mul_assoc,hu',mul_right_comm, hprod]
    ring

end KSOdd
