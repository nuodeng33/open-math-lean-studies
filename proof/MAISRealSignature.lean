module

public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Signature of a real quadratic form and of weighted algebra traces

The number of positive diagonal weights is invariant under isometry:
the positive coordinate subspace injects into the positive coordinates
of any other diagonalization. Negative weights follow by negating the
form. Weighted traces on real factors contribute a sign, and those on
complex factors have signature zero.
-/

open Module QuadraticMap SignType

namespace MAIS.RealSignature

noncomputable section

def diagonalSignature {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℤ :=
  ∑ i, (sign (w i) : ℤ)

private abbrev PositiveIndex {ι : Type*} (w : ι → ℝ) := {i // 0 < w i}

private def positiveEmbedding {ι : Type*} (w : ι → ℝ) :
    (PositiveIndex w → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => if h : 0 < w i then LinearMap.proj ⟨i, h⟩ else 0

private def positiveProjection {ι : Type*} (w : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (PositiveIndex w → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj i.val

private theorem positive_on_embedding {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (x : PositiveIndex w → ℝ) (hx : x ≠ 0) :
    0 < weightedSumSquares ℝ w (positiveEmbedding w x) := by
  classical
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hx (funext hz)
  obtain ⟨i, hi⟩ := hn
  simp only [weightedSumSquares_apply, smul_eq_mul, positiveEmbedding,
    LinearMap.pi_apply]
  apply Finset.sum_pos'
  · intro j _
    by_cases hj : 0 < w j
    · simp only [dite_eq_left hj, LinearMap.proj_apply]
      exact mul_nonneg hj.le (mul_self_nonneg _)
    · simp [hj]
  · refine ⟨i.val, Finset.mem_univ _, ?_⟩
    simp only [dite_eq_left i.property, LinearMap.proj_apply, Subtype.coe_eta]
    exact mul_pos i.property (mul_self_pos.mpr hi)

private theorem nonpositive_of_zero_projection {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (x : ι → ℝ) (hx : positiveProjection w x = 0) :
    weightedSumSquares ℝ w x ≤ 0 := by
  rw [weightedSumSquares_apply]
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : 0 < w i
  · have hxi : x i = 0 := congrFun hx ⟨i, hi⟩
    simp [hxi]
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (mul_self_nonneg _)

private theorem positiveIndex_mono {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ)
    (e : (weightedSumSquares ℝ w).IsometryEquiv (weightedSumSquares ℝ v)) :
    Nat.card (PositiveIndex w) ≤ Nat.card (PositiveIndex v) := by
  classical
  let f := (positiveProjection v).comp (e.toLinearEquiv.toLinearMap.comp (positiveEmbedding w))
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    by_contra hn
    have h₁ := positive_on_embedding w x hn
    have h₂ := nonpositive_of_zero_projection v (e (positiveEmbedding w x)) hx
    rw [e.map_app] at h₂
    exact h₁.not_ge h₂
  have h := f.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] using h

private theorem diagonalSignature_eq_count {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    diagonalSignature w =
      (Nat.card (PositiveIndex w) : ℤ) - Nat.card (PositiveIndex (-w)) := by
  classical
  rw [diagonalSignature, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    ← Finset.sum_sub_distrib, Pi.neg_apply, neg_pos]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (w i) 0 with h | h | h
  · simp [h, h.not_gt, sign_neg]
  · simp [h]
  · simp [h, h.not_gt, sign_pos]

/-- Any isometry between two real diagonal forms preserves their signature,
even if some coordinates have weight zero. -/
theorem diagonalSignature_eq_of_isometry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ)
    (e : (weightedSumSquares ℝ w).IsometryEquiv (weightedSumSquares ℝ v)) :
    diagonalSignature w = diagonalSignature v := by
  have hp := le_antisymm (positiveIndex_mono w v e) (positiveIndex_mono v w e.symm)
  have hnEquiv : (weightedSumSquares ℝ (-w)).IsometryEquiv (weightedSumSquares ℝ (-v)) :=
    { e.toLinearEquiv with
      map_app' := fun x => by
        change weightedSumSquares ℝ (-v) (e x) = weightedSumSquares ℝ (-w) x
        have h := e.map_app x
        simpa only [weightedSumSquares_apply, smul_eq_mul, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib] using congrArg Neg.neg h }
  have hn := le_antisymm (positiveIndex_mono (-w) (-v) hnEquiv)
    (positiveIndex_mono (-v) (-w) hnEquiv.symm)
  rw [diagonalSignature_eq_count, diagonalSignature_eq_count, hp, hn]

/-- A signature is certified by a diagonalization. The size of the diagonal
is part of the certificate, allowing zero-dimensional factors. -/
def HasSignature {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Q : QuadraticForm ℝ M) (s : ℤ) : Prop :=
  ∃ n : ℕ, ∃ w : Fin n → ℝ, Q.Equivalent (weightedSumSquares ℝ w) ∧ diagonalSignature w = s

theorem HasSignature.unique {M : Type*} [AddCommGroup M] [Module ℝ M]
    {Q : QuadraticForm ℝ M} {a b : ℤ} (ha : HasSignature Q a) (hb : HasSignature Q b) :
    a = b := by
  obtain ⟨n, w, ⟨e⟩, rfl⟩ := ha
  obtain ⟨m, v, ⟨f⟩, rfl⟩ := hb
  exact diagonalSignature_eq_of_isometry w v (e.symm.trans f)

theorem hasSignature_of_isometry {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℝ M] [Module ℝ N] {Q : QuadraticForm ℝ M} {P : QuadraticForm ℝ N}
    (e : Q.IsometryEquiv P) {s : ℤ} (h : HasSignature P s) : HasSignature Q s := by
  obtain ⟨n, w, ⟨ew⟩, hs⟩ := h
  exact ⟨n, w, ⟨e.trans ew⟩, hs⟩

theorem hasSignature_weightedSumSquares {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    HasSignature (weightedSumSquares ℝ w) (diagonalSignature w) := by
  classical
  let e := Fintype.equivFin ι
  let u : Fin (Fintype.card ι) → ℝ := w ∘ e.symm
  refine ⟨_, u, ⟨{
    toFun := fun x j => x (e.symm j)
    invFun := fun x i => x (e i)
    left_inv := fun x => funext fun i => by simp
    right_inv := fun x => funext fun i => by simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    map_app' := ?_ }⟩, ?_⟩
  · intro x
    simp only [weightedSumSquares_apply, smul_eq_mul]
    exact Equiv.sum_comp e.symm (fun i => w i * (x i * x i))
  · exact Equiv.sum_comp e.symm (fun i => (sign (w i) : ℤ))

theorem exists_hasSignature {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M) : ∃ s, HasSignature Q s := by
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_signType_weighted_sum_squared
  exact ⟨_, hasSignature_of_isometry e (hasSignature_weightedSumSquares _)⟩

theorem HasSignature.prod {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℝ M] [Module ℝ N] {Q : QuadraticForm ℝ M} {P : QuadraticForm ℝ N}
    {a b : ℤ} (ha : HasSignature Q a) (hb : HasSignature P b) :
    HasSignature (Q.prod P) (a + b) := by
  obtain ⟨n, w, ⟨e⟩, rfl⟩ := ha
  obtain ⟨m, v, ⟨f⟩, rfl⟩ := hb
  apply hasSignature_of_isometry (e.prod f)
  let z : Fin n ⊕ Fin m → ℝ := Sum.elim w v
  have h : diagonalSignature z = diagonalSignature w + diagonalSignature v := by
    exact Fintype.sum_sum_type _
  rw [← h]
  apply hasSignature_of_isometry _ (hasSignature_weightedSumSquares z)
  refine { (LinearEquiv.sumPiEquivProdPi ℝ (Fin n) (Fin m) (fun _ => ℝ)).symm with
    map_app' := ?_ }
  intro x
  simp only [weightedSumSquares_apply, QuadraticMap.prod_apply, smul_eq_mul, Fintype.sum_sum_type]
  rfl

/-- The quadratic form associated with the Hermite pairing
`(x,y) ↦ Tr(g*x*y)`. -/
def weightedTrace {A : Type*} [CommRing A] [Algebra ℝ A] (g : A) :
    QuadraticForm ℝ A :=
  ((Algebra.traceForm ℝ A).comp (LinearMap.mulLeft ℝ g) LinearMap.id).toQuadraticMap

@[simp] theorem weightedTrace_apply {A : Type*} [CommRing A] [Algebra ℝ A] (g x : A) :
    weightedTrace g x = Algebra.trace ℝ A (g * x * x) :=
  rfl

def weightedTrace_isometryOfAlgEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (e : A ≃ₐ[ℝ] B) (g : A) :
    (weightedTrace g).IsometryEquiv (weightedTrace (e g)) where
  __ := e.toLinearEquiv
  map_app' x := by
    change weightedTrace (e g) (e x) = weightedTrace g x
    simp only [weightedTrace_apply, ← map_mul]
    exact Algebra.trace_eq_of_algEquiv e _

theorem hasSignature_weightedTrace_prod {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] [Module.Finite ℝ A] [Module.Finite ℝ B]
    (g : A × B) {a b : ℤ} (ha : HasSignature (weightedTrace g.1) a)
    (hb : HasSignature (weightedTrace g.2) b) :
    HasSignature (weightedTrace g) (a + b) := by
  apply hasSignature_of_isometry _ (ha.prod hb)
  exact { LinearEquiv.refl ℝ (A × B) with
    map_app' := fun x => by
      change (weightedTrace g.1).prod (weightedTrace g.2) x = weightedTrace g x
      simp only [QuadraticMap.prod_apply, weightedTrace_apply,
        Algebra.trace_prod_apply, Prod.fst_mul, Prod.snd_mul] }

theorem hasSignature_weightedTrace_real (g : ℝ) :
    HasSignature (weightedTrace g) (sign g : ℤ) := by
  let w : Fin 1 → ℝ := fun _ => g
  have hw : diagonalSignature w = (sign g : ℤ) := by simp [diagonalSignature, w]
  rw [← hw]
  apply hasSignature_of_isometry _ (hasSignature_weightedSumSquares w)
  exact { (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm with
    map_app' := fun x => by simp [w, mul_assoc] }

theorem hasSignature_weightedTrace_complex (g : ℂ) :
    HasSignature (weightedTrace g) 0 := by
  by_cases hg : g = 0
  · subst g
    let w : Fin 2 → ℝ := fun _ => 0
    have hw : diagonalSignature w = 0 := by simp [diagonalSignature, w]
    rw [← hw]
    apply hasSignature_of_isometry _ (hasSignature_weightedSumSquares w)
    exact { Complex.basisOneI.equivFun with
      map_app' := fun x => by simp [w] }
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq g (by decide : 0 < 2)
  have hcn : c ≠ 0 := by
    intro hz
    exact hg (by simp [← hc, hz])
  let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (LinearMap.mulLeft ℝ c)
    ⟨fun x y hxy => mul_left_cancel₀ hcn hxy, fun x =>
      ⟨c⁻¹ * x, by simp [LinearMap.mulLeft_apply, hcn]⟩⟩
  let w : Fin 2 → ℝ := ![2, -2]
  have hw : diagonalSignature w = 0 := by norm_num [diagonalSignature, w, Fin.sum_univ_two]
  rw [← hw]
  apply hasSignature_of_isometry _ (hasSignature_weightedSumSquares w)
  refine { e.trans Complex.basisOneI.equivFun with map_app' := ?_ }
  intro x
  change weightedSumSquares ℝ w (Complex.basisOneI.equivFun (c * x)) = weightedTrace g x
  have hs : g * x * x = (c * x) * (c * x) := by rw [← hc]; ring
  have he : Complex.basisOneI.equivFun (c * x) = ![(c * x).re, (c * x).im] :=
    Complex.coe_basisOneI_repr _
  rw [he, weightedTrace_apply, hs, Algebra.trace_complex_apply]
  simp [weightedSumSquares_apply, Fin.sum_univ_two, w, Complex.mul_re]
  ring

end

#print axioms MAIS.RealSignature.diagonalSignature_eq_of_isometry
#print axioms MAIS.RealSignature.HasSignature.unique
#print axioms MAIS.RealSignature.hasSignature_weightedTrace_prod
#print axioms MAIS.RealSignature.hasSignature_weightedTrace_real
#print axioms MAIS.RealSignature.hasSignature_weightedTrace_complex

end MAIS.RealSignature
