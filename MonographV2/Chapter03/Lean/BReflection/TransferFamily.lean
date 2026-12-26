module
public import BReflection.TransferChunkSoundness
@[expose] public section
namespace MultiplicationBudget.BReflection

/-- A common nilpotent coefficient and its exact inverse-guard equation cannot coexist. -/
theorem ideal_one_of_pow_inverse {R : Type*} [CommRing R] (I : Ideal R)
    (x j : R) (k : ℕ) (hpow : x^k ∈ I) (hguard : j*x-1 ∈ I) : (1 : R) ∈ I := by
  have hp : (Ideal.Quotient.mk I x)^k = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpow
  have hg0 := Ideal.Quotient.eq_zero_iff_mem.mpr hguard
  have hg : Ideal.Quotient.mk I j * Ideal.Quotient.mk I x = 1 := by
    apply sub_eq_zero.mp
    simpa only [map_sub,map_mul,map_one] using hg0
  have h := congrArg (fun z : R ⧸ I => z^k) hg
  rw [mul_pow,hp,mul_zero,one_pow] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_one] using h.symm)

noncomputable def rawIdeal (p n uFuel : ℕ) (raws : List ℕ) : Ideal (MvPolynomial (Fin n) (ZMod p)) :=
  Ideal.span {g | ∃ raw ∈ raws, g = spolyToMvPoly p n (unpackSPoly uFuel raw)}

theorem rawIdeal_mono (p n uFuel : ℕ) {a b : List ℕ} (h : ∀ r ∈ a, r ∈ b) :
    rawIdeal p n uFuel a ≤ rawIdeal p n uFuel b := by
  unfold rawIdeal
  apply Ideal.span_mono
  rintro g ⟨r,hr,rfl⟩
  exact ⟨r,h r hr,rfl⟩

theorem rawIdeal_member (p n uFuel : ℕ) (raws : List ℕ) (raw : ℕ) (h : raw ∈ raws) :
    spolyToMvPoly p n (unpackSPoly uFuel raw) ∈ rawIdeal p n uFuel raws :=
  Ideal.subset_span ⟨raw,h,rfl⟩

/-- A single common power-membership certificate covers every inverse guard, preserving exact originals. -/
theorem family_inverse_unit (p n uFuel : ℕ) (common : List ℕ) (guard : ℕ)
    (x j : MvPolynomial (Fin n) (ZMod p)) (k : ℕ)
    (hpow : x^k ∈ rawIdeal p n uFuel common)
    (hg : spolyToMvPoly p n (unpackSPoly uFuel guard) = j*x-1) :
    (1 : MvPolynomial (Fin n) (ZMod p)) ∈ rawIdeal p n uFuel (common++[guard]) := by
  apply ideal_one_of_pow_inverse _ x j k
  · exact rawIdeal_mono p n uFuel (fun r hr => List.mem_append_left _ hr) hpow
  · rw [← hg]
    exact rawIdeal_member p n uFuel _ _ (by simp)

#print axioms family_inverse_unit
end MultiplicationBudget.BReflection
