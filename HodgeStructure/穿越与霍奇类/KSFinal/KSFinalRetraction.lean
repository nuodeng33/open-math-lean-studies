import KSFinalProjection

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


/-- Change the *right* correcting letter only, preserving the regular action. -/
def switchFactor (Q : QuadraticForm K M) (u v : M) (j : ℕ) : even Q :=
  if (j : ZMod 2) = 0 then 1 else
    (Q u)⁻¹ • (⟨ι Q u * ι Q v, ι_mul_ι_mem_evenOdd_zero Q u v⟩ : even Q)

theorem switch_letter (u v : M) (hu : Q u ≠ 0) (j : ℕ) :
    rightLetter Q u j * (switchFactor Q u v j).val = rightLetter Q v j := by
  by_cases h : (j : ZMod 2) = 0
  · simp [rightLetter,switchFactor,h]
  · simp only [rightLetter,switchFactor,ite_eq_right h,Subalgebra.coe_smul]
    rw [mul_smul_comm, ← mul_assoc, ι_sq_scalar, ← Algebra.smul_def,inv_smul_smul₀ hu]

def switchRight (Q : QuadraticForm K M) (u v : M) (j : ℕ) :
    Module.End K (Module.End K (even Q)) :=
  LinearMap.compRight K (LinearMap.mulRight K (switchFactor Q u v j))

theorem switchRight_val (Q : QuadraticForm K M) (u v : M) (j : ℕ) (T : Module.End K (even Q))
    (x : even Q) :
    (switchRight Q u v j T x).val = (T x).val * (switchFactor Q u v j).val := rfl

theorem switchRight_transport (u v : M) (j : ℕ) (g : spinGroup Q) (T : Module.End K (even Q)) :
    switchRight Q u v j (spinConj g T) = spinConj g (switchRight Q u v j T) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [switchRight_val,spinConj_val,spinConj_val,switchRight_val,mul_assoc]

variable [Invertible (2 : K)]

theorem switchRight_observe (u v : M) (hu : Q u ≠ 0) (j : ℕ) (a : ⋀[K]^j M) :
    switchRight Q u v j (observe Q u j a) = observe Q v j a := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [switchRight_val,observe_val,observe_val,mul_assoc,switch_letter u v hu]

namespace Frame
variable {n : ℕ} (B : Frame Q n)

def retract (i : Fin n) (u : M) (j : ℕ) : Module.End K (even Q) →ₗ[K] ⋀[K]^j M :=
  (B.piece (parityIndex i j) j).comp (switchRight Q u (B.b i.succ) j)

theorem retract_observe (i : Fin n) (u : M) (hu : Q u ≠ 0) (j : ℕ) (a : ⋀[K]^j M) :
    B.retract i u j (observe Q u j a) = a := by
  rw [retract,LinearMap.comp_apply,switchRight_observe _ _ hu,B.piece_observe]

theorem retract_transport (i : Fin n) (u : M) (j : ℕ) (g : spinGroup Q)
    (T : Module.End K (even Q)) :
    B.retract i u j (spinConj g T) =
      exteriorPower.map j (spinAction g).toLinearMap (B.retract i u j T) := by
  rw [retract,LinearMap.comp_apply,switchRight_transport,piece_transport,LinearMap.comp_apply]

end Frame

/-- Over the ground field, for *every* exterior power and every nonisotropic
    correcting vector. No appeal to semisimplicity or extension of scalars. -/
theorem split_observe [FiniteDimensional K M]
    (hq : (QuadraticMap.associated Q).SeparatingLeft) (hn : 2 ≤ Module.finrank K M)
    (u : M) (hu : Q u ≠ 0) (j : ℕ) :
    ∃ r : Module.End K (even Q) →ₗ[K] ⋀[K]^j M,
      r.comp (observe Q u j) = LinearMap.id ∧
      (∀ g : spinGroup Q, r.comp (spinConj g) =
        (exteriorPower.map j (spinAction g).toLinearMap).comp r) ∧
      (∀ g : spinGroup Q, (observe Q u j).comp (exteriorPower.map j (spinAction g).toLinearMap) =
        (spinConj g).comp (observe Q u j)) := by
  obtain ⟨B⟩ := Frame.exists_frame (n := Module.finrank K M - 1) hq (by omega)
  let i : Fin (Module.finrank K M - 1) := ⟨0, by omega⟩
  exact ⟨B.retract i u j,LinearMap.ext (B.retract_observe i u hu j),
    fun g => LinearMap.ext (B.retract_transport i u j g),
    fun g => LinearMap.ext (observe_conj g u j)⟩

end
end KSFinal
