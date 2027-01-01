import OrbitRankRoots
open Polynomial

namespace OrbitRank
variable {R S G ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
variable (A : ι → R[X]) (ε : R →+* S) (ρ : G → R →+* R)
    (σ : G → Equiv.Perm ι) (hε : ∀ i, (A i).map ε = 0)
    (hρ : ∀ g i, (A i).map (ρ g) = A (σ g i))

include σ hε hρ in
theorem descends :
    (residue A).map (mapRingHom (Ideal.Quotient.mk (cut ε ρ))) = 0 := by
  ext k l
  rw [← transport, coeff_zero, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (guarded A ε ρ σ hε hρ k l)

theorem nil (f : R →+* S) (h : (residue A).map (mapRingHom f) = 0) (i : ι) :
    ((A i).map f) ^ Fintype.card ι = 0 := by
  unfold residue at h
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_prod, sub_eq_zero] at h
  have he := congrArg (eval (mapRingHom f (A i))) h
  rw [eval_prod, eval_pow, eval_X] at he
  exact he.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [eval_sub, eval_X, eval_C, sub_self]))

include σ hε hρ in
theorem above (i : ι) (k m : ℕ) (hk : Fintype.card ι ≤ k) :
    ((A i ^ k).coeff m) ∈ cut ε ρ := by
  let f := Ideal.Quotient.mk (cut ε ρ)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, Polynomial.map_pow]
  have hz := nil A f (descends A ε ρ σ hε hρ) i
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  rw [hd, pow_add, hz, zero_mul, coeff_zero]

theorem low (p : R[X]) (q k m : ℕ) (hr : p.natDegree ≤ q) (hm : k * q < m) :
    (p ^ k).coeff m = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left k hr)) hm

include σ hε hρ in
theorem consequence (q m : ℕ) (hr : ∀ i, (A i).natDegree ≤ q)
    (hm : (Fintype.card ι - 1) * q < m) (i : ι) (k : ℕ) :
    ((A i ^ k).coeff m) ∈ cut ε ρ := by
  rcases le_or_gt (Fintype.card ι) k with hk | hk
  · exact above A ε ρ σ hε hρ i k m hk
  · rw [low (A i) q k m (hr i) (lt_of_le_of_lt
      (Nat.mul_le_mul_right q (Nat.le_sub_one_of_lt hk)) hm)]
    exact Submodule.zero_mem _
end OrbitRank
