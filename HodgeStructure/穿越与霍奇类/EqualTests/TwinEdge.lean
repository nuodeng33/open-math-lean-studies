import TwinGrid

namespace LocalArity
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {x y : R}

theorem rel_diff (hp : IsRelPrime x y) : IsRelPrime x (y-x) := by
  intro d hd h
  exact hp hd ((dvd_sub_left hd).mp h)

theorem pair_diff (x y : R) : pair x (y-x) = pair x y := by
  simpa [sub_eq_add_neg] using rotate x y (-1)

variable [IsDomain R] [DecompositionMonoid R]

theorem edge_absent (hx : x ≠ 0) (hy : y ≠ 0) (hp : IsRelPrime x y)
    (hn : (1:R) ∉ pair x y) (k : ℕ) :
    x^k ∉ pair (x^(k+1)) y := by
  intro h
  apply hn
  apply (corner (i:=k) (j:=0) hx hy hp (c:=1)).mp
  simpa using h

theorem even_absent (hx : x ≠ 0) (hy : y ≠ 0) (hp : IsRelPrime x y)
    (hn : (1:R) ∉ pair x y) (k : ℕ) : y^k ∉ evenBox x y k := by
  have he : pair y x = pair x y := sup_comm _ _
  have ht : pair (x^(k+1)) (y^(k+1)) ≤ pair (y^(k+1)) x := by
    apply sup_le _ le_sup_left
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact (pair _ _).pow_mem_of_mem (second _ _) _ (Nat.succ_pos k)
  exact fun e => edge_absent hy hx hp.symm (by rwa [he]) k (ht e)

theorem bent_absent (hx : x ≠ 0) (hz : y-x ≠ 0) (hp : IsRelPrime x y)
    (hn : (1:R) ∉ pair x y) (k : ℕ) : y^(2*k) ∉ bentBox x y k := by
  intro h
  let L := pair (x^(k+1)) (y-x)
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hw : x^(k+1) ∣ y^k*(y^k-(y-x)*v) := by
    rw [mul_sub,← pow_add,←two_mul,←mul_assoc (y^k),←eq_sub_of_add_eq he]
    exact Ideal.mem_span_singleton.mp ha
  have hr := hp.pow.dvd_of_dvd_mul_left hw
  have hn' : y^k ∈ L := by
    have h0 : y^k-(y-x)*v + (y-x)*v ∈ L :=
      Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr hr,_,
        Ideal.mem_span_singleton.mpr ⟨v,rfl⟩,rfl⟩
    rwa [sub_add_cancel] at h0
  have hu : y^k - x^k ∈ L := L.mem_of_dvd (sub_dvd_pow_sub_pow y x k) (second _ _)
  have hbad := L.sub_mem hn' hu
  rw [sub_sub_cancel] at hbad
  exact edge_absent hx hz (rel_diff hp) (by rwa [pair_diff]) k hbad

end
end LocalArity
