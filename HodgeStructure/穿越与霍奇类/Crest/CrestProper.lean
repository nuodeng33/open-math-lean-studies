import CrestDepth

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {p q : ℕ}

theorem rotate {R : Type*} [CommRing R] (x y c : R) :
    pair x (y+x*c) = pair x y := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact (pair x y).add_mem (second x y) (Ideal.mul_mem_right c _ (first x y))
  · apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    have h := (pair x (y+x*c)).sub_mem (second x _) (Ideal.mul_mem_right c _ (first x _))
    rwa [add_sub_cancel_right] at h

theorem prime_int (hp : p.Prime) : Prime (p : ℤ[X]) := by
  simpa using prime_C_iff.mpr (Nat.prime_iff_prime_int.mp hp)

theorem does_not_divide (hp : p.Prime) (hq : 0 < q) (c : ℤ[X]) :
    ¬ (p:ℤ[X]) ∣ X^q + 1 + (p:ℤ[X])*c := by
  intro h
  have hq' := (dvd_add_left (dvd_mul_right (p : ℤ[X]) c)).mp h
  have hg : C (p:ℤ) ∣ (X^q + 1 : ℤ[X]) := by simpa using hq'
  have hh := (C_dvd_iff_dvd_coeff _ _).mp hg q
  apply (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  simpa [coeff_add,coeff_one,hq.ne'] using hh

theorem proper_stair (hp : p.Prime) (hq : 0 < q) : (1:ℤ[X]) ∉ stair p q := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb
  let f := Int.castRingHom (ZMod p)
  have hf : (X^q + 1 : (ZMod p)[X]) ∣ (1 : (ZMod p)[X]) := by
    refine ⟨v.map f,?_⟩
    have he := congrArg (Polynomial.map f) e
    simpa [Polynomial.map_add,Polynomial.map_mul,f] using he.symm
  have hz := natDegree_le_of_dvd hf (by exact one_ne_zero)
  have hh : natDegree (X^q + 1 : (ZMod p)[X]) = q := by
    simp
  rw [hh,natDegree_one] at hz
  omega

end
end LocalArity
