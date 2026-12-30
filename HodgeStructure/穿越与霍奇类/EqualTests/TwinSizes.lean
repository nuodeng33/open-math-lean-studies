import TwinEdge

namespace LocalArity
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  {x y : R}

theorem quotient_step (hx : x ≠ 0) (hp : IsRelPrime x y) (k : ℕ) (a : R) :
    x*a ∈ pair (x^(k+1)) y ↔ a ∈ pair (x^k) y := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hv
    have ht : x ∣ s := hp.dvd_of_dvd_mul_left (by
      rw [eq_sub_of_add_eq' e]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self x (Nat.succ_ne_zero _)) _))
    obtain ⟨b,rfl⟩ := ht
    refine Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨r,rfl⟩,
      _,Ideal.mem_span_singleton.mpr ⟨b,rfl⟩,?_⟩
    apply mul_left_cancel₀ hx
    linear_combination e
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨r,rfl⟩,
      _,Ideal.mem_span_singleton.mpr ⟨x*s,rfl⟩,by ring⟩

def liftRep (I : Ideal R) (a : R ⧸ I) := Classical.choose (Ideal.Quotient.mk_surjective a)

omit [IsDomain R] [DecompositionMonoid R] in
theorem lift_value (I : Ideal R) (a : R ⧸ I) : Ideal.Quotient.mk I (liftRep I a) = a :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective a)

theorem layer_size (hx : x ≠ 0) (hp : IsRelPrime x y) (k : ℕ) :
    Nonempty (((R ⧸ pair x y) × (R ⧸ pair (x^k) y)) ≃ (R ⧸ pair (x^(k+1)) y)) := by
  let A := pair x y
  let B := pair (x^k) y
  let C := pair (x^(k+1)) y
  have hc : C ≤ A := by
    apply sup_le _ le_sup_right
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact A.pow_mem_of_mem (first _ _) _ (Nat.succ_pos _)
  let f : ((R ⧸ A) × (R ⧸ B)) → R ⧸ C := fun z =>
    Ideal.Quotient.mk C (liftRep A z.1 + x*liftRep B z.2)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    have hs : liftRep A a + x*liftRep B b - (liftRep A c + x*liftRep B d) ∈ C :=
      Ideal.Quotient.eq.mp he
    have hg := Ideal.Quotient.eq.mpr (hc hs)
    have hz : Ideal.Quotient.mk A x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (first _ _)
    simp only [map_add,map_mul,hz,zero_mul,add_zero,lift_value] at hg
    subst c
    rw [add_sub_add_left_eq_sub,←mul_sub,quotient_step hx hp] at hs
    have he' := Ideal.Quotient.eq.mpr (show liftRep B b - liftRep B d ∈ B from hs)
    simp only [lift_value] at he'
    rw [he']
  · intro u
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective u
    let a := Ideal.Quotient.mk A t
    have h : t-liftRep A a ∈ A := Ideal.Quotient.eq.mp (lift_value A a).symm
    obtain ⟨r,hr,s,hs,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hr
    let b := Ideal.Quotient.mk B v
    refine ⟨(a,b),Eq.symm (Ideal.Quotient.eq.mpr ?_)⟩
    change t - (liftRep A a + x*liftRep B b) ∈ C
    have h0 : v-liftRep B b ∈ B := Ideal.Quotient.eq.mp (lift_value B b).symm
    have h1 : s ∈ C := (le_sup_right : Ideal.span {y} ≤ C) hs
    rw [show t - (liftRep A a + x*liftRep B b) = x*(v-liftRep B b)+s by linear_combination -e]
    exact C.add_mem ((quotient_step hx hp _ _).mpr h0) h1

end
end LocalArity
