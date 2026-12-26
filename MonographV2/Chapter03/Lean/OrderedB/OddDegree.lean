module

public import OrderedB.FunctionField

/-! An odd field degree permits every real embedding of the base to extend to the source. Apply this to the ordered, unquotiented raw program. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology MvPolynomial IntermediateField
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

theorem odd_fixed_point {A : Type*} [Fintype A] (σ : A → A)
    (hσ : Function.Involutive σ) (h : Odd (Fintype.card A)) :
    ∃ x : A, σ x = x := by
  classical
  have hp : σ^[2^1] = id := by
    funext x
    exact hσ x
  have hc := Equiv.Perm.card_fixedPoints_modEq hp
  rw [Nat.odd_iff] at h
  change Fintype.card A % 2 = Fintype.card (Function.fixedPoints σ) % 2 at hc
  have hpos : 0 < Fintype.card (Function.fixedPoints σ) := by omega
  obtain ⟨x,hx⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨x,hx⟩

theorem odd_extension {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharZero K] [FiniteDimensional K L] (h : Odd (Module.finrank K L)) (e : K →+* ℝ) :
    ∃ f : L →+* ℝ, ∀ x, f (algebraMap K L x) = e x := by
  classical
  let : Algebra K ℂ := (Complex.ofRealHom.comp e).toAlgebra
  let σ : (L →ₐ[K] ℂ) → (L →ₐ[K] ℂ) := fun f =>
    { (starRingEnd ℂ).comp f.toRingHom with
      commutes' := by
        intro r
        change starRingEnd ℂ (f (algebraMap K L r)) = _
        rw [f.commutes]
        exact Complex.conj_ofReal (e r) }
  have hs : Function.Involutive σ := by
    intro f
    apply DFunLike.ext
    intro x
    exact star_star (f x)
  obtain ⟨f,hf⟩ := odd_fixed_point σ hs ((AlgHom.card K L ℂ).symm ▸ h)
  have hr (x : L) : ∃ y : ℝ, f x = (y:ℂ) :=
    Complex.conj_eq_iff_real.mp (DFunLike.congr_fun hf x)
  choose g hg using hr
  let φ : L →+* ℝ := {
    toFun := g
    map_zero' := by apply Complex.ofReal_injective; rw [← hg,map_zero,Complex.ofReal_zero]
    map_one' := by apply Complex.ofReal_injective; rw [← hg,map_one,Complex.ofReal_one]
    map_add' := fun x y => by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_add,← hg,← hg,← hg,map_add]
    map_mul' := fun x y => by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul,← hg,← hg,← hg,map_mul] }
  refine ⟨φ,fun x => ?_⟩
  apply Complex.ofReal_injective
  change (g (algebraMap K L x) : ℂ) = _
  rw [← hg]
  exact f.commutes x

def label (i : Fin 33) : Kfield :=
  ⟨family i,subset_adjoin ℚ _ (Set.mem_range_self i)⟩

def specify {v : Slots ℝ} (hv : AlgebraicIndependent ℚ v) : Kfield →ₐ[ℚ] ℝ :=
  (IntermediateField.adjoin ℚ (Set.range v)).val.comp
    (family_independent.aevalEquivField.symm.trans hv.aevalEquivField).toAlgHom

lemma label_value {v : Slots ℝ} (hv : AlgebraicIndependent ℚ v) (i : Fin 33) :
    specify hv (label i) = v i := by
  let x : Lfield := generators i
  have hx : family_independent.aevalEquivField x = label i := by
    apply Subtype.ext
    exact (family_independent.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans
      (aeval_X _ _)
  change ((hv.aevalEquivField (family_independent.aevalEquivField.symm (label i))) : ℝ) = v i
  rw [← hx,AlgEquiv.symm_apply_apply]
  exact (hv.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (aeval_X _ _)

theorem odd_raw (h : Odd N) {v : Slots ℝ} (hv : AlgebraicIndependent ℚ v) :
    ∃ w : Slots ℝ, vec (raw w) = v := by
  have := degree_finite
  obtain ⟨f,hf⟩ := odd_extension (L := Lfield) h (specify hv).toRingHom
  refine ⟨f ∘ generators,?_⟩
  rw [← map_vec]
  exact funext fun i => (hf (label i)).trans (label_value hv i)

theorem odd_dense (h : Odd N) : SixDenseAt 32 := by
  intro v hv
  have h' : Dense (Upper.coefficientOutputs 32) := by
    apply independent_dense.mono
    intro y hy
    obtain ⟨w,hw⟩ := odd_raw h hy
    have ht : y (Fin.last 32) ≠ 0 := by
      intro hz
      have hh := (algebraicIndependent_iff_injective_aeval.mp hy)
      apply X_ne_zero (R := ℚ) (Fin.last 32)
      exact hh (by rw [aeval_X,hz,map_zero])
    have hd : (raw w).natDegree = 32 := le_antisymm (raw_budget w).2
      (Polynomial.le_natDegree_of_ne_zero (show (raw w).coeff 32 ≠ 0 by rw [← hw] at ht; exact ht))
    exact ⟨raw w,6,le_rfl,(raw_budget w).1,hd,fun i => (congrFun hw i).symm⟩
  exact h' v

theorem dSix_of_odd (h : Odd N) : dSix = 32 :=
  dSix_eq_thirty_two_iff.mpr (odd_dense h)

theorem even_of_thirty (h : dSix = 30) : Even N := by
  by_contra hn
  have he := dSix_of_odd (Nat.not_even_iff_odd.mp hn)
  omega

end
end MultiplicationBudget.OrderedB
