import KSFinalSigns

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]


variable (F : Family K I A)

def Z : Subalgebra K A := Subalgebra.centralizer K (Set.range F.E)

omit [Fintype I] [DecidableEq I] in
theorem mem_Z (z : A) : z ∈ F.Z ↔ ∀ i, F.τ i z = z := by
  simp only [Z,Subalgebra.mem_centralizer_iff,Set.forall_mem_range,F.τ_fixed]

theorem translate_sign (s : Finset I) (z : F.Z) (i : I) :
    F.τ i ((F.word s).val * z.val) =
      if i ∈ label s then -((F.word s).val * z.val) else (F.word s).val * z.val := by
  rw [F.τ_mul, (F.mem_Z z.val).mp z.property i, F.word_sign]
  split <;> simp

theorem strip (s : Finset I) (x : A)
    (hx : ∀ i, F.τ i x = if i ∈ label s then -x else x) :
    ((F.word s)⁻¹).val * x ∈ F.Z := by
  rw [F.mem_Z]
  intro i
  have h := F.τ_mul i (F.word s).val (((F.word s)⁻¹).val * x)
  rw [Units.mul_inv_cancel_left, F.word_sign, hx] at h
  apply (F.word s).isUnit.mul_left_cancel
  rw [Units.mul_inv_cancel_left]
  split at h
  · rw [neg_mul] at h
    exact (neg_inj.mp h).symm
  · exact h.symm

def synthesize : (Finset I → F.Z) →ₗ[K] A where
  toFun z := ∑ s, (F.word s).val * (z s).val
  map_add' x y := by simp only [Pi.add_apply,Subalgebra.coe_add,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,Subalgebra.coe_smul,mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

omit [DecidableEq I] in
theorem synthesize_val (z : Finset I → F.Z) :
    F.synthesize z = ∑ s, (F.word s).val * (z s).val := rfl

theorem synthesize_single (s : Finset I) (z : F.Z) :
    F.synthesize (Pi.single s z) = (F.word s).val * z.val := by
  rw [synthesize_val, Finset.sum_eq_single_of_mem s (Finset.mem_univ _) (by
    intro t _ ht
    simp [Pi.single_eq_of_ne ht])]
  rw [Pi.single_eq_same]

variable [Invertible (2 : K)]

theorem synthesize_surjective (hn : Fintype.card I % 2 = 0) : Function.Surjective F.synthesize := by
  change ∀ x, x ∈ F.synthesize.range
  apply signs_span F.τ F.τ_involution F.τ_commute
  intro s x hx
  have hz : ((F.word (label s))⁻¹).val * x ∈ F.Z := by
    apply F.strip
    rw [label_involutive hn s]
    exact hx
  exact ⟨Pi.single (label s) ⟨_, hz⟩,
    (F.synthesize_single _ _).trans (Units.mul_inv_cancel_left _ x)⟩

theorem synthesize_injective (hn : Fintype.card I % 2 = 0) : Function.Injective F.synthesize := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  let f := fun s => (F.word s).val * (z s).val
  have hs : ∀ s i, F.τ i (f (label s)) = if i ∈ s then -(f (label s)) else f (label s) := by
    intro s i
    unfold f
    rw [F.translate_sign, label_involutive hn s]
  have hsum : ∑ s, f (label s) = 0 := (Equiv.sum_comp (labelEquiv hn) f).trans hz
  have h := signs_independent F.τ (fun s => f (label s)) hs hsum
  funext s
  have hh := h (label s)
  rw [label_involutive hn s] at hh
  apply Subtype.ext
  apply (F.word s).isUnit.mul_left_cancel
  exact hh.trans (mul_zero _).symm

/-- The full Wedderburn-style decomposition is obtained by sign separation in
    the given ambient algebra. There are no scalar extension hypotheses. -/
def centralExpansion (hn : Fintype.card I % 2 = 0) : (Finset I → F.Z) ≃ₗ[K] A :=
  LinearEquiv.ofBijective F.synthesize
    ⟨F.synthesize_injective hn, F.synthesize_surjective hn⟩

theorem resolve (hn : Fintype.card I % 2 = 0) (x : A) :
    (∑ s, (F.word s).val * ((F.centralExpansion hn).symm x s).val) = x :=
  (F.centralExpansion hn).apply_symm_apply x

theorem rank_central [FiniteDimensional K A] (hn : Fintype.card I % 2 = 0) :
    2^(Fintype.card I) * Module.finrank K F.Z = Module.finrank K A := by
  have h := (F.centralExpansion hn).finrank_eq
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    smul_eq_mul] at h
  exact h

omit [Fintype I] [DecidableEq I] in
theorem rank_eight (G : Family K (Fin 8) (Matrix (Fin 32) (Fin 32) K)) :
    Module.finrank K G.Z = 4 := by
  have h := G.rank_central (by decide)
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,Module.finrank_self] at h
  omega

end Family
end
end KSFinal
