import KSFinalFrame

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}
namespace Frame
variable (B : Frame Q n) [Invertible (2 : K)]


theorem wrap_even (u v : M) {x : CliffordAlgebra Q} (hx : x ∈ even Q) :
    ι Q u * x * ι Q v ∈ even Q := by
  apply involute_fixed_even
  rw [map_mul,map_mul,involute_ι,involute_ι,involute_eq_of_mem_even hx,neg_mul,neg_mul_neg]

theorem letters_even (l : List (Fin n)) {x : CliffordAlgebra Q} (hx : x ∈ even Q) :
    ι Q (B.b 0) ^ l.length * x * B.letters l ∈ even Q := by
  induction l generalizing x with
  | nil => simpa [letters_nil] using hx
  | cons a l ih =>
    rw [List.length_cons,pow_succ,letters_cons]
    simpa only [mul_assoc] using ih (wrap_even (B.b 0) (B.b a.succ) hx)

theorem single_even (s : Finset (Fin n)) (a x : even Q) :
    a.val * B.frontWord s * x.val * B.tailWord s ∈ even Q := by
  have hs := B.letters_even s.toList x.property
  rw [Finset.length_toList] at hs
  rw [mul_assoc, mul_assoc, ← mul_assoc (B.frontWord s)]
  exact (even Q).mul_mem a.property hs

def assemble : (Finset (Fin n) → even Q) →ₗ[K] Module.End K (even Q) :=
  LinearMap.mk₂ K
    (fun a x => ⟨∑ s, (a s).val * B.frontWord s * x.val * B.tailWord s,
      (even Q).sum_mem fun s _ => B.single_even s (a s) x⟩)
    (fun a b x => Subtype.ext (by
      simp only [Pi.add_apply, Subalgebra.coe_add, add_mul, Finset.sum_add_distrib]))
    (fun c a x => Subtype.ext (by
      simp only [Pi.smul_apply, Subalgebra.coe_smul, smul_mul_assoc, Finset.smul_sum]))
    (fun a x y => Subtype.ext (by
      simp only [Subalgebra.coe_add, mul_add, add_mul, Finset.sum_add_distrib]))
    (fun c a x => Subtype.ext (by
      simp only [Subalgebra.coe_smul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]))

theorem assemble_val (a : Finset (Fin n) → even Q) (x : even Q) :
    (B.assemble a x).val = ∑ s, (a s).val * B.frontWord s * x.val * B.tailWord s := rfl

theorem assemble_injective : Function.Injective B.assemble := by
  intro a b h
  have hz : ∀ x : even Q, (∑ s, ((a s).val * B.frontWord s - (b s).val * B.frontWord s)
      * x.val * B.tailWord s) = 0 := by
    intro x
    simp only [sub_mul,Finset.sum_sub_distrib,← B.assemble_val, h, sub_self]
  funext s
  exact Subtype.ext ((B.front_unit s).mul_right_cancel (sub_eq_zero.mp (B.separate hz s)))

omit [Invertible (2 : K)] in
private theorem finite_end_test {I W : Type*} [AddCommGroup W] [Module K W]
    [Fintype I] [FiniteDimensional K W] {L : (I → W) →ₗ[K] Module.End K W}
    (h : Module.finrank K (I → W) = Module.finrank K (Module.End K W))
    (hi : Function.Injective L) : Function.Bijective L :=
  ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩

theorem assemble_bijective : Function.Bijective B.assemble := by
  let := finite_even Q B.b
  exact finite_end_test (rank_coefficients B.b _ (B.norm 0)) B.assemble_injective

/-- The endomorphism algebra as a vector space. The right factors are arbitrary
    products of all but one basis letter. No spin classification is needed. -/
def expansion : (Finset (Fin n) → even Q) ≃ₗ[K] Module.End K (even Q) :=
  LinearEquiv.ofBijective B.assemble B.assemble_bijective

def coeff (s : Finset (Fin n)) : Module.End K (even Q) →ₗ[K] CliffordAlgebra Q :=
  (LinearMap.mulRight K (B.frontWord s)).comp
    ((even Q).val.toLinearMap.comp ((LinearMap.proj s).comp B.expansion.symm.toLinearMap))

theorem coeff_val (s : Finset (Fin n)) (T : Module.End K (even Q)) :
    B.coeff s T = (B.expansion.symm T s).val * B.frontWord s := rfl

theorem reconstruct (T : Module.End K (even Q)) (x : even Q) :
    (∑ s, B.coeff s T * x.val * B.tailWord s) = (T x).val := by
  simp only [coeff_val, ← assemble_val]
  change (B.expansion (B.expansion.symm T) x).val = _
  rw [LinearEquiv.apply_symm_apply]

end Frame
end
end KSFinal
