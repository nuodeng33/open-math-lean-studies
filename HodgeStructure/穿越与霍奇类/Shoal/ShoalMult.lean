import ShoalDrop

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
  {K : Submodule R (ι → R)} {I J : Ideal R} {r : ℕ}

theorem full (h : redundant K r) (hr : r < Fintype.card ι) :
    coefficients K = ⊤ := by
  by_contra hn
  obtain ⟨M,hM,hc⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨v,hv,_,i,_,hi⟩ := h M hM univ (by simpa using hr)
  exact hi (hc (entry hv i))

theorem enforced (h : ∀ M : Ideal R, M.IsMaximal → branches M I r)
    (hr : r < Fintype.card ι) (z : ι → R) :
    coefficients (relations z I) = ⊤ :=
  full (fun M hM => local_relation hM (h M hM) z) hr

def multipliers (K : Submodule R (ι → R)) (r : ℕ) : Ideal R where
  carrier := {a : R | ∀ v ∈ K, a • v ∈ localRows K r}
  zero_mem' := by
    intro v _
    rw [zero_smul]
    exact (localRows K r).zero_mem
  add_mem' := by
    intro a b ha hb v hv
    rw [add_smul]
    exact (localRows K r).add_mem (ha _ hv) (hb _ hv)
  smul_mem' := by
    intro a b hb v hv
    rw [smul_eq_mul,mul_smul]
    exact (localRows K r).smul_mem a (hb v hv)

theorem last_layer (h : redundant K r) (hr : r+1 = Fintype.card ι) :
    multipliers K r = coefficients (drop K) := by
  ext a
  have he := kill_iff (full h (by omega)) a
  rw [drop,← hr,Nat.add_sub_cancel] at he
  rw [drop,← hr,Nat.add_sub_cancel]
  exact he

theorem transfer (hIJ : I ≤ J) (h : ∀ M : Ideal R, M.IsMaximal → branches M J r)
    {a : R} (ha : ∀ b ∈ J, a*b ∈ I) (z : ι → R) :
    a ∈ multipliers (relations z I) (r+1) := by
  intro v hv
  let L : (ι → R) →ₗ[R] (ι → R) := a • LinearMap.id
  have ht : localRows (relations z J) (r+1) ≤
      (localRows (relations z I) (r+1)).comap L := by
    apply Submodule.span_le.mpr
    rintro u ⟨hu,T,hn,hf⟩
    change a • u ∈ localRows (relations z I) (r+1)
    refine Submodule.subset_span ⟨?_,T,hn,?_⟩
    · change read z (a • u) ∈ I
      rw [read_mul]
      exact ha _ hu
    · intro i hi
      rw [Pi.smul_apply,hf _ hi,smul_zero]
  rw [arity h z] at ht
  exact ht (show v ∈ relations z J from hIJ hv)

theorem combination (z : ι → R) (J : R → Ideal R)
    (b : Set R) (he : ∀ a ∈ b, I ≤ J a)
    (h : ∀ a ∈ b, ∀ M : Ideal R, M.IsMaximal → branches M (J a) r)
    (ha : ∀ a ∈ b, ∀ x ∈ J a, a*x ∈ I) :
    Ideal.span b ≤ multipliers (relations z I) (r+1) := by
  exact Ideal.span_le.mpr fun a hb => transfer (he a hb) (h a hb) (ha a hb) z

end
end LocalArity
