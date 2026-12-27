module
public import ReflectionB.Geometric
public import DropUnion.SemiDimensionBound
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block

-- Source DropUnion.PolynomialFiber33
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open MvPolynomial Algebra Set IntermediateField OrderedB
open scoped nonZeroDivisors
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

abbrev PolynomialFamily33 := Fin 33 → OrderedB.MP 33
abbrev RealPolynomialFiber33 (F : PolynomialFamily33) (p : Fin 33 → ℝ) :=
  {w : Fin 33 → ℝ // (fun k=>aeval w (F k))=p}

theorem polynomial_input_independent33_legacyResidual (F : PolynomialFamily33) (w : Fin 33 → ℝ)
    (h : AlgebraicIndependent ℚ (fun k=>aeval w (F k))) : AlgebraicIndependent ℚ w := by
  let S := Algebra.adjoin ℚ (Set.range w)
  let u := ReflectionB.liftCoords w
  have he : S.val.comp (aeval u) = aeval w := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [u,ReflectionB.liftCoords]
  have hy : AlgebraicIndependent ℚ (fun k=>aeval u (F k)) := by
    apply AlgebraicIndependent.of_comp S.val
    change AlgebraicIndependent ℚ (fun k=>S.val (aeval u (F k)))
    have hh : (fun k=>S.val (aeval u (F k)))=(fun k=>aeval w (F k)) := funext (fun k=>DFunLike.congr_fun he (F k))
    rwa [hh]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range u)) S := by
    rw [Algebra.isAlgebraic_def]
    intro x
    have hx : x ∈ Algebra.adjoin ℚ (Set.range u) := by
      change x ∈ Algebra.adjoin ℚ (Set.range (ReflectionB.liftCoords w))
      rw [ReflectionB.generated_top]; trivial
    exact isAlgebraic_algebraMap (A := S) (⟨x,hx⟩ : Algebra.adjoin ℚ (Set.range u))
  have hx := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ u hy.cardinalMk_le_trdeg
  exact hx.1.map (f := S.val) Subtype.val_injective.injOn

def fieldFamily33 (F : PolynomialFamily33) : Fin 33 → OrderedB.Lfield :=
  fun k=>algebraMap (OrderedB.MP 33) OrderedB.Lfield (F k)

def fieldBase33 (F : PolynomialFamily33) : IntermediateField ℚ OrderedB.Lfield :=
  IntermediateField.adjoin ℚ (Set.range (fieldFamily33 F))

theorem realize_family33 (F : PolynomialFamily33) (w : Fin 33 → ℝ) (h : AlgebraicIndependent ℚ w) (k : Fin 33) :
    ReflectionB.realize h (fieldFamily33 F k)=aeval w (F k) := by
  let f := ReflectionB.realize h
  have he : f.comp (IsScalarTower.toAlgHom ℚ (OrderedB.MP 33) OrderedB.Lfield) = aeval w := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (OrderedB.generators i)=aeval w (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X]
    exact congrFun (ReflectionB.realize_value h) i
  exact DFunLike.congr_fun he (F k)

theorem fieldBase33_finite (F : PolynomialFamily33) (hF : AlgebraicIndependent ℚ (fieldFamily33 F)) :
    FiniteDimensional (fieldBase33 F) OrderedB.Lfield := by
  have : Algebra.IsAlgebraic (OrderedB.MP 33) OrderedB.Lfield := IsLocalization.isAlgebraic OrderedB.Lfield (OrderedB.MP 33)⁰
  have hx : IsTranscendenceBasis ℚ OrderedB.generators :=
    (IsTranscendenceBasis.mvPolynomial (Fin 33) ℚ).algebraMap_comp
  have hb := hF.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.symm.le
  have : Algebra.IsAlgebraic (fieldBase33 F) OrderedB.Lfield := hb.isAlgebraic_field
  have : Algebra.EssFiniteType (OrderedB.MP 33) OrderedB.Lfield := .of_isLocalization _ (OrderedB.MP 33)⁰
  have : Algebra.EssFiniteType ℚ OrderedB.Lfield := .comp ℚ (OrderedB.MP 33) _
  have : Algebra.EssFiniteType (fieldBase33 F) OrderedB.Lfield := .of_comp ℚ (fieldBase33 F) OrderedB.Lfield
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem finite_real_polynomial_fiber33 (F : PolynomialFamily33) (p : Fin 33 → ℝ) (hp : AlgebraicIndependent ℚ p) :
    Finite (RealPolynomialFiber33 F p) := by
  classical
  let T := RealPolynomialFiber33 F p
  have wi (w : T) : AlgebraicIndependent ℚ w.val := polynomial_input_independent33_legacyResidual F w.val (w.property.symm ▸ hp)
  rcases isEmpty_or_nonempty T with hEmpty | hNonempty
  · let := hEmpty; infer_instance
  let w0 : T := Classical.choice hNonempty
  have hFamily : AlgebraicIndependent ℚ (fieldFamily33 F) := by
    apply AlgebraicIndependent.of_comp (ReflectionB.realize (wi w0))
    change AlgebraicIndependent ℚ (fun k=>ReflectionB.realize (wi w0) (fieldFamily33 F k))
    simp_rw [realize_family33]
    rw [w0.property]; exact hp
  let K := fieldBase33 F
  have : FiniteDimensional K OrderedB.Lfield := fieldBase33_finite F hFamily
  let base : K→ₐ[ℚ]ℝ := (ReflectionB.realize (wi w0)).comp K.val
  let : Algebra K ℝ := base.toRingHom.toAlgebra
  have extBase (w : T) : (ReflectionB.realize (wi w)).comp K.val=base := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨k,rfl⟩
    change ReflectionB.realize (wi w) (fieldFamily33 F k)=ReflectionB.realize (wi w0) (fieldFamily33 F k)
    rw [realize_family33,realize_family33]
    exact (congrFun w.property k).trans (congrFun w0.property k).symm
  let embed (w : T) : OrderedB.Lfield→ₐ[K]ℝ := {
    (ReflectionB.realize (wi w)).toRingHom with
    commutes' := fun r=>DFunLike.congr_fun (extBase w) r }
  apply Finite.of_injective embed
  intro w v he
  apply Subtype.ext
  have hw : embed w ∘ OrderedB.generators = w.val := ReflectionB.realize_value (wi w)
  have hv : embed v ∘ OrderedB.generators = v.val := ReflectionB.realize_value (wi v)
  exact hw.symm.trans (by rw [he,hv])
#print axioms polynomial_input_independent33_legacyResidual
#print axioms finite_real_polynomial_fiber33
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- An earlier source group retained this theorem under a suffixed name.
public section
namespace MultiplicationBudget.DropUnion
theorem polynomial_input_independent33 (F : PolynomialFamily33) (w : Fin 33 → ℝ)
    (h : AlgebraicIndependent ℚ (fun k => MvPolynomial.aeval w (F k))) :
    AlgebraicIndependent ℚ w :=
  polynomial_input_independent33_legacyResidual F w h
#print axioms polynomial_input_independent33
end MultiplicationBudget.DropUnion
end

-- Source DropUnion.GenericIncidenceFinite
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
noncomputable section
set_option maxHeartbeats 2000000

def normBasis25R {R : Type*} [CommRing R] (s : Rank32.Shape) (u : Fin 25 → R) : Fin 8 → R[X] :=
  let a : R[X] := X * X
  let B : R[X] := X ^ 4 + C (u 0) * X ^ 3
  let C8 : R[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
  let D12 : R[X] := (B + C (u 4) * X + C (u 5) * a) *
    (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)
  match s with
  | .square16 =>
    let E16 : R[X] := (B + C (u 9) * X + C (u 10) * a) *
      (D12 + C (u 11) * X + C (u 12) * a + C (u 13) * B + C (u 14) * C8)
    let F32 : R[X] :=
      (E16 + C (u 15) * X + C (u 16) * a + C (u 17) * B + C (u 18) * C8 + C (u 19) * D12) *
      (E16 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
    fun idx => match idx.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => B | 4 => C8 | 5 => D12 | 6 => E16 | _ => F32
  | .product20 =>
    let E20 : R[X] := (C8 + C (u 9) * X + C (u 10) * a + C (u 11) * B) *
      (D12 + C (u 12) * X + C (u 13) * a + C (u 14) * B + C (u 15) * C8)
    let F32 : R[X] := (D12 + C (u 16) * X + C (u 17) * a + C (u 18) * B + C (u 19) * C8) *
      (E20 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
    fun idx => match idx.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => B | 4 => C8 | 5 => D12 | 6 => E20 | _ => F32
  | .product24 =>
    let E24 : R[X] := (D12 + C (u 9) * X + C (u 10) * a + C (u 11) * B + C (u 12) * C8) *
      (D12 + C (u 13) * X + C (u 14) * a + C (u 15) * B + C (u 16) * C8)
    let F32 : R[X] := (C8 + C (u 17) * X + C (u 18) * a + C (u 19) * B) *
      (E24 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
    fun idx => match idx.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => B | 4 => C8 | 5 => D12 | 6 => E24 | _ => F32

theorem normBasis25R_real (s : Rank32.Shape) (u : Fin 25 → ℝ) (j : Fin 8) : normBasis25R s u j=normPolyBasis25 s u j := rfl

theorem normBasis25R_map {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T)
    (s : Rank32.Shape) (u : Fin 25 → R) (j : Fin 8) : (normBasis25R s u j).map f=normBasis25R s (f ∘ u) j := by
  cases s <;> fin_cases j <;> simp [normBasis25R,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]

def normGatePart33 {R : Type*} (w : Fin 33→R) : Fin 25→R := fun j=>w (Fin.castAdd 8 j)
def normReadPart33 {R : Type*} (w : Fin 33→R) : Fin 8→R := fun j=>w (Fin.natAdd 25 j)

def normOutput33 {R : Type*} [CommRing R] (s : Rank32.Shape) (w : Fin 33 → R) : R[X] :=
  ∑ j : Fin 8, C (normReadPart33 w j)*normBasis25R s (normGatePart33 w) j

theorem normOutput33_map {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T)
    (s : Rank32.Shape) (w : Fin 33→R) : (normOutput33 s w).map f = normOutput33 s (f ∘ w) := by
  simp only [normOutput33,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,normBasis25R_map]
  rfl

def normEvalMP33 (s : Rank32.Shape) : PolynomialFamily33 := fun k=>
  (normOutput33 s (MvPolynomial.X : Fin 33→OrderedB.MP 33)).coeff k.val

theorem normEvalMP33_eval (s : Rank32.Shape) (w : Fin 33→ℝ) (k : Fin 33) :
    MvPolynomial.aeval w (normEvalMP33 s k)=(normOutput33 s w).coeff k.val := by
  let f : OrderedB.MP 33→ₐ[ℚ]ℝ := MvPolynomial.aeval w
  have h := normOutput33_map f.toRingHom s (MvPolynomial.X : Fin 33→OrderedB.MP 33)
  have he : f.toRingHom ∘ MvPolynomial.X = w := funext (fun i=>MvPolynomial.aeval_X _ _)
  rw [he] at h
  have hh := congrArg (fun p : ℝ[X]=>p.coeff k.val) h
  rw [Polynomial.coeff_map] at hh
  exact hh

theorem normProj25_subspace (s : Rank32.Shape) (u : Fin 25→ℝ) :
    subspaceOfProj (normProj25 s u)=Submodule.span ℝ (Set.range (normBasis25 s u)) := by
  obtain ⟨hfr,hsp⟩ := span_gramSchmidt8 (linearIndependent_normBasis25 s u)
  unfold normProj25; rw [subspaceOfProj_projOfFrame hfr,hsp]

def actualSpacesOfShape : Rank32.Shape→Set Mat33
  | .square16=>ActualSpacesA
  | .product20=>ActualSpacesB
  | .product24=>ActualSpacesC

theorem actualSpacesOfShape_subset_Gr8 (s : Rank32.Shape) : actualSpacesOfShape s⊆Gr8 := by
  cases s
  · exact ActualSpacesA_subset_Gr8
  · exact ActualSpacesB_subset_Gr8
  · exact ActualSpacesC_subset_Gr8

theorem actual_fixed_projector_lift (s : Rank32.Shape) {p : E32} {P : Mat33}
    (hP : P∈actualSpacesOfShape s) (hfix : matVec33 P p=p) :
    ∃ w : RealPolynomialFiber33 (normEvalMP33 s) p,
      normProj25 s (normGatePart33 w.val)=P := by
  obtain ⟨u,hu⟩ := actualSpaces_subset_range_normProj25 s hP
  have hmem : p∈Submodule.span ℝ (Set.range (normBasis25 s u)) := by
    rw [←normProj25_subspace,hu,mem_subspaceOfProj_iff]
    exact hfix
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let w : Fin 33→ℝ := Fin.append u c
  have hgate : normGatePart33 w=u := by funext j; exact Fin.append_left u c j
  have hread : normReadPart33 w=c := by funext j; exact Fin.append_right u c j
  have hp : (fun k=>MvPolynomial.aeval w (normEvalMP33 s k))=p := by
    funext k
    rw [normEvalMP33_eval,normOutput33,hgate,hread,finsetSum_coeff]
    simp_rw [normBasis25R_real,Polynomial.coeff_C_mul]
    have he := congrFun hc k
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normBasis25,polyToE32,LinearMap.coe_mk,AddHom.coe_mk] using he
  exact ⟨⟨w,hp⟩,by change normProj25 s (normGatePart33 w)=P; rw [hgate,hu]⟩

theorem finite_actual_fixed_projectors (s : Rank32.Shape) {p : E32} (hi : AlgebraicIndependent ℚ p) :
    ({P : Mat33 | P∈actualSpacesOfShape s ∧ matVec33 P p=p}).Finite := by
  let T := RealPolynomialFiber33 (normEvalMP33 s) p
  have : Finite T := finite_real_polynomial_fiber33 (normEvalMP33 s) p hi
  let g : T→Mat33 := fun w=>normProj25 s (normGatePart33 w.val)
  exact (Set.finite_range g).subset (fun P hP=>actual_fixed_projector_lift s hP.1 hP.2)

theorem finite_actual_collar_zeros (s : Rank32.Shape) {p : E32} (hp : 0<p (Fin.last 32)) (hi : AlgebraicIndependent ℚ p) :
    ({P : Mat33 | P∈actualSpacesOfShape s ∧ collarSection p P=0}).Finite := by
  apply (finite_actual_fixed_projectors s hi).subset
  intro P hP
  exact ⟨hP.1,((collarSection_zero_iff hp (actualSpacesOfShape_subset_Gr8 s hP.1)).1).mp hP.2⟩

theorem actual_fixed_projector_independent_lift (s : Rank32.Shape) {p : E32} {P : Mat33}
    (hi : AlgebraicIndependent ℚ p) (hP : P∈actualSpacesOfShape s) (hf : matVec33 P p=p) :
    ∃ w : Fin 33→ℝ, AlgebraicIndependent ℚ w ∧ (fun k=>MvPolynomial.aeval w (normEvalMP33 s k))=p ∧ normProj25 s (normGatePart33 w)=P := by
  obtain ⟨w,hw⟩:=actual_fixed_projector_lift s hP hf
  exact ⟨w.val,polynomial_input_independent33 _ _ (w.property.symm ▸ hi),w.property,hw⟩
#print axioms finite_actual_fixed_projectors
#print axioms finite_actual_collar_zeros
#print axioms actual_fixed_projector_independent_lift
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BReflection.SquareZeroTaylor
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.BReflection
open MvPolynomial
open scoped BigOperators
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
theorem aeval_square_zero_taylor (p : MvPolynomial (Fin n) R) (x d : Fin n → S)
    (hd : ∀ i j, d i*d j=0) :
    aeval (fun i => x i+d i) p = aeval x p + ∑ i : Fin n, aeval x (pderiv i p)*d i := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    rw [map_mul,hp,aeval_X,map_mul,aeval_X]
    have hz : (∑ i : Fin n, aeval x (pderiv i p)*d i)*d j=0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [mul_assoc,hd i j,mul_zero]
    have hX (i : Fin n) : aeval x (pderiv i (X j : MvPolynomial (Fin n) R)) = if j=i then 1 else 0 := by
      by_cases h : j=i
      · subst j; simp
      · rw [pderiv_X_of_ne h,map_zero]; simp [h]
    simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,Finset.sum_add_distrib]
    simp_rw [hX]
    have ha : (∑ i : Fin n, aeval x (pderiv i p)*x j*d i) = (∑ i : Fin n, aeval x (pderiv i p)*d i)*x j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hb : (∑ i : Fin n, aeval x p*(if j=i then 1 else 0)*d i)=aeval x p*d j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · simp
    rw [ha,hb]
    linear_combination hz
end MultiplicationBudget.BReflection

end
end PhysicalPart3

-- Source DropUnion.PolynomialJacobian33
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open MvPolynomial OrderedB TrivSqZeroExt
open scoped nonZeroDivisors
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

abbrev RealDual33 := DualNumber ℝ

def dualInput33 (w v : Fin 33 → ℝ) : Fin 33→RealDual33 := fun j=>inl (w j)+inr (v j)

theorem dual_eval33 (w v : Fin 33→ℝ) (q : OrderedB.MP 33) :
    aeval (dualInput33 w v) q = inl (aeval w q) +
      inr (∑ j : Fin 33, aeval w (pderiv j q)*v j) := by
  let x : Fin 33→RealDual33 := fun j=>inl (w j)
  let d : Fin 33→RealDual33 := fun j=>inr (v j)
  have hz : ∀ i j, d i*d j=0 := by intro i j; exact inr_mul_inr ℝ _ _
  have hinl : (TrivSqZeroExt.inlAlgHom ℚ ℝ ℝ).comp (aeval w)=aeval x := by
    apply MvPolynomial.algHom_ext
    intro i; simp [x]
  have hval (P : OrderedB.MP 33) : aeval x P = (inl (aeval w P):RealDual33) := (DFunLike.congr_fun hinl P).symm
  change aeval (fun j=>x j+d j) q = _
  rw [BReflection.aeval_square_zero_taylor q x d hz,hval]
  simp_rw [hval]
  apply TrivSqZeroExt.ext
  · simp [d,TrivSqZeroExt.fst_sum,TrivSqZeroExt.fst_mul]
  · simp [d,TrivSqZeroExt.snd_sum]

theorem dual_units33 (w v : Fin 33→ℝ) (hw : AlgebraicIndependent ℚ w) :
    ∀ y : (OrderedB.MP 33)⁰,IsUnit (aeval (dualInput33 w v) y.val) := by
  intro y
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,dual_eval33]
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_inl,TrivSqZeroExt.fst_inr,add_zero,isUnit_iff_ne_zero]
  intro he
  exact (mem_nonZeroDivisors_iff_ne_zero.mp y.property)
    ((algebraicIndependent_iff_injective_aeval.mp hw) (he.trans (map_zero (aeval w)).symm))

def dualLift33 (w v : Fin 33→ℝ) (hw : AlgebraicIndependent ℚ w) : OrderedB.Lfield→ₐ[ℚ]RealDual33 :=
  IsLocalization.liftAlgHom (S:=OrderedB.Lfield) (M:=(OrderedB.MP 33)⁰) (dual_units33 w v hw)

theorem dualLift33_at_poly (w v : Fin 33→ℝ) (hw : AlgebraicIndependent ℚ w) (q : OrderedB.MP 33) :
    dualLift33 w v hw (algebraMap (OrderedB.MP 33) OrderedB.Lfield q)=aeval (dualInput33 w v) q := by
  unfold dualLift33
  rw [IsLocalization.liftAlgHom_apply,IsLocalization.lift_eq]
  rfl

theorem dual_fst_kernel_nil : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom ℚ ℝ ℝ).toRingHom) := by
  refine ⟨2,?_⟩
  change (RingHom.ker (TrivSqZeroExt.fstHom ℚ ℝ ℝ).toRingHom)^2=⊥
  rw [pow_two (RingHom.ker (TrivSqZeroExt.fstHom ℚ ℝ ℝ).toRingHom)]
  apply le_antisymm _ bot_le
  apply Ideal.mul_le.mpr
  intro a ha b hb
  change a.fst=0 at ha
  change b.fst=0 at hb
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_mul,ha,hb]
  · simp [ha,hb]

theorem polynomialJacobian33_kernel_zero (F : PolynomialFamily33) (w v : Fin 33→ℝ)
    (h : AlgebraicIndependent ℚ (fun k=>aeval w (F k)))
    (hv : ∀ k, (∑ j : Fin 33,aeval w (pderiv j (F k))*v j)=0) : v=0 := by
  classical
  have hw := polynomial_input_independent33_legacyResidual F w h
  let g1 := dualLift33 w v hw
  let g2 := (TrivSqZeroExt.inlAlgHom ℚ ℝ ℝ).comp (ReflectionB.realize hw)
  have hred : (TrivSqZeroExt.fstHom ℚ ℝ ℝ).toRingHom.comp g1.toRingHom=(ReflectionB.realize hw).toRingHom := by
    apply IsLocalization.ringHom_ext (OrderedB.MP 33)⁰
    apply RingHom.ext
    intro q
    change (g1 (algebraMap (OrderedB.MP 33) OrderedB.Lfield q)).fst=ReflectionB.realize hw (algebraMap (OrderedB.MP 33) OrderedB.Lfield q)
    dsimp only [g1]
    rw [dualLift33_at_poly,dual_eval33]
    simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_inl,TrivSqZeroExt.fst_inr,add_zero]
    let FR : PolynomialFamily33 := fun _=>q
    exact (realize_family33 FR w hw 0).symm
  have hFamily : AlgebraicIndependent ℚ (fieldFamily33 F) := by
    apply AlgebraicIndependent.of_comp (ReflectionB.realize hw)
    change AlgebraicIndependent ℚ (fun k=>ReflectionB.realize hw (fieldFamily33 F k))
    simp_rw [realize_family33]
    exact h
  let K := fieldBase33 F
  have : FiniteDimensional K OrderedB.Lfield := fieldBase33_finite F hFamily
  have hK : g1.comp K.val=g2.comp K.val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨k,rfl⟩
    change g1 (fieldFamily33 F k)=g2 (fieldFamily33 F k)
    change dualLift33 w v hw (algebraMap (OrderedB.MP 33) OrderedB.Lfield (F k))=inl (ReflectionB.realize hw (fieldFamily33 F k))
    rw [dualLift33_at_poly,dual_eval33,hv k,realize_family33]
    simp
  let base : K→ₐ[ℚ]RealDual33 := g2.comp K.val
  let : Algebra K RealDual33 := base.toRingHom.toAlgebra
  let G1 : OrderedB.Lfield→ₐ[K]RealDual33 := {g1.toRingHom with commutes' := fun r=>DFunLike.congr_fun hK r}
  let G2 : OrderedB.Lfield→ₐ[K]RealDual33 := {g2.toRingHom with commutes' := fun _=>rfl}
  have : Algebra.FormallyUnramified K OrderedB.Lfield := Algebra.FormallyUnramified.of_isSeparable K OrderedB.Lfield
  have he : G1=G2 := Algebra.FormallyUnramified.ext' (TrivSqZeroExt.fstHom ℚ ℝ ℝ).toRingHom dual_fst_kernel_nil G1 G2 (fun x=>DFunLike.congr_fun hred x)
  funext i
  have hi := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun he (OrderedB.generators i))
  change (dualLift33 w v hw (algebraMap (OrderedB.MP 33) OrderedB.Lfield (MvPolynomial.X i))).snd=(inl (ReflectionB.realize hw (OrderedB.generators i)):RealDual33).snd at hi
  rw [dualLift33_at_poly,MvPolynomial.aeval_X,dualInput33] at hi
  simpa using hi

#print axioms polynomialJacobian33_kernel_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.PolynomialDerivative33
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2000000
abbrev Point33 := Fin 33 → ℝ

def slopeAt33 (w : Point33) (f : OrderedB.MP 33) : Point33 →L[ℝ] ℝ :=
  ∑ j : Fin 33, aeval w (pderiv j f) • ContinuousLinearMap.proj j

theorem slopeAt33_apply (w : Point33) (f : OrderedB.MP 33) (v : Point33) :
    slopeAt33 w f v = ∑ j : Fin 33, aeval w (pderiv j f)*v j := by
  rw [slopeAt33,_root_.sum_apply]
  rfl

lemma slopeAt33_add (w : Point33) (f g : OrderedB.MP 33) :
    slopeAt33 w (f+g) = slopeAt33 w f + slopeAt33 w g := by
  simp [slopeAt33,add_smul,Finset.sum_add_distrib]

lemma slopeAt33_mul (w : Point33) (f g : OrderedB.MP 33) :
    slopeAt33 w (f*g)=aeval w f • slopeAt33 w g + aeval w g • slopeAt33 w f := by
  simp only [slopeAt33,pderiv_mul,map_mul,map_add,add_smul,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

lemma slopeAt33_X (w : Point33) (i : Fin 33) :
    slopeAt33 w (MvPolynomial.X i)=ContinuousLinearMap.proj i := by
  classical
  rw [slopeAt33,Finset.sum_eq_single i]
  · simp [pderiv_X]
  · intro j _ ne
    simp [pderiv_X,Pi.single_eq_of_ne (Ne.symm ne)]
  · simp

lemma slopeAt33_constant (w : Point33) (a : ℚ) :
    slopeAt33 w (MvPolynomial.C a)=0 := by simp [slopeAt33]

theorem strictEval33 (w : Point33) (f : OrderedB.MP 33) :
    HasStrictFDerivAt (fun x : Point33=>aeval x f) (slopeAt33 w f) w := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C,slopeAt33_constant]
    exact hasStrictFDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add,slopeAt33_add]
    exact hf.add hg
  | mul_X f i h =>
    have he : HasStrictFDerivAt (fun x : Point33=>aeval x (MvPolynomial.X i : OrderedB.MP 33)) (slopeAt33 w (MvPolynomial.X i)) w := by
      simp only [aeval_X,slopeAt33_X]
      exact (ContinuousLinearMap.proj i : Point33 →L[ℝ] ℝ).hasStrictFDerivAt
    rw [slopeAt33_mul]
    simpa only [Pi.mul_def,map_mul] using h.mul he

def polynomialCoords33 (F : PolynomialFamily33) (w : Point33) : Point33 := fun k=>aeval w (F k)
def linearizationAt33 (F : PolynomialFamily33) (w : Point33) : Point33→L[ℝ]Point33 := ContinuousLinearMap.pi (fun k=>slopeAt33 w (F k))

theorem strictPolynomialCoords33 (F : PolynomialFamily33) (w : Point33) :
    HasStrictFDerivAt (polynomialCoords33 F) (linearizationAt33 F w) w :=
  hasStrictFDerivAt_pi'.mpr (fun k=>strictEval33 w (F k))

theorem linearizationAt33_injective (F : PolynomialFamily33) (w : Point33)
    (h : AlgebraicIndependent ℚ (polynomialCoords33 F w)) : Function.Injective (linearizationAt33 F w) := by
  intro a b hab
  have hd : linearizationAt33 F w (a-b)=0 := by rw [map_sub,hab,sub_self]
  have hv : a-b=0 := polynomialJacobian33_kernel_zero F w (a-b) h (by
    intro k
    have hk := congrFun hd k
    change slopeAt33 w (F k) (a-b)=0 at hk
    rwa [slopeAt33_apply] at hk)
  exact sub_eq_zero.mp hv

noncomputable def polynomialDerivativeEquiv33 (F : PolynomialFamily33) (w : Point33)
    (h : AlgebraicIndependent ℚ (polynomialCoords33 F w)) : Point33 ≃L[ℝ] Point33 :=
  (LinearEquiv.ofBijective (linearizationAt33 F w).toLinearMap
    ⟨linearizationAt33_injective F w h,
      LinearMap.injective_iff_surjective.mp (linearizationAt33_injective F w h)⟩).toContinuousLinearEquiv

theorem polynomialDerivativeEquiv33_apply (F : PolynomialFamily33) (w : Point33)
    (h : AlgebraicIndependent ℚ (polynomialCoords33 F w)) (v : Point33) :
    polynomialDerivativeEquiv33 F w h v=linearizationAt33 F w v := rfl

theorem strictPolynomialDerivativeEquiv33 (F : PolynomialFamily33) (w : Point33)
    (h : AlgebraicIndependent ℚ (polynomialCoords33 F w)) :
    HasStrictFDerivAt (polynomialCoords33 F) (polynomialDerivativeEquiv33 F w h).toContinuousLinearMap w := by
  convert strictPolynomialCoords33 F w using 1
  ext v k
  rfl

def normIncidence33 (s : Rank32.Shape) (w : Point33) : Point33 := fun k => (normOutput33 s w).coeff k.val

theorem normIncidence33_eq (s : Rank32.Shape) : normIncidence33 s=polynomialCoords33 (normEvalMP33 s) := by
  funext w k
  exact (normEvalMP33_eval s w k).symm

theorem strictNormIncidence33 (s : Rank32.Shape) (w : Point33)
    (h : AlgebraicIndependent ℚ (normIncidence33 s w)) :
    ∃ L : Point33 ≃L[ℝ] Point33, HasStrictFDerivAt (normIncidence33 s) L.toContinuousLinearMap w := by
  rw [normIncidence33_eq] at h ⊢
  exact ⟨polynomialDerivativeEquiv33 _ _ h,strictPolynomialDerivativeEquiv33 _ _ h⟩
#print axioms strictNormIncidence33
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.NormResidualChart
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 2000000

def normPivotIndex (s : Rank32.Shape) (j : Fin 8) : Fin 33 :=
  ⟨wirePivotDeg s j,Nat.lt_succ_of_le ((wirePolyBasis35_triangular s 0).2.1 j)⟩

theorem normPivotIndex_injective (s : Rank32.Shape) : Function.Injective (normPivotIndex s) := by
  intro i j hij
  exact (wirePolyBasis35_triangular s 0).1.injective (congrArg Fin.val hij)

def normPivotMatrix {R : Type*} [CommRing R] (s : Rank32.Shape) (u : Fin 25→R) : Matrix (Fin 8) (Fin 8) R :=
  fun i j => (normBasis25R s u j).coeff (normPivotIndex s i).val

theorem normPivotMatrix_det (s : Rank32.Shape) (u : Fin 25→ℝ) : (normPivotMatrix s u).det=1 := by
  have ht : (normPivotMatrix s u).IsUpperTriangular := by
    intro i j hij
    change (normBasis25R s u j).coeff (wirePivotDeg s i)=0
    rw [normBasis25R_real]
    exact (normPolyBasis25_triangular s u j).1 _ ((wirePolyBasis35_triangular s 0).1 hij)
  rw [Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_eq_one
  intro i _
  change (normBasis25R s u i).coeff (wirePivotDeg s i)=1
  rw [normBasis25R_real]
  exact (normPolyBasis25_triangular s u i).2

def normPivotRead {R : Type*} [CommRing R] (s : Rank32.Shape) (u : Fin 25→R) (p : Fin 33→R) : Fin 8→R :=
  (normPivotMatrix s u).adjugate *ᵥ (p ∘ normPivotIndex s)

def normCanonicalInput {R : Type*} [CommRing R] (s : Rank32.Shape) (u : Fin 25→R) (p : Fin 33→R) : Fin 33→R := Fin.append u (normPivotRead s u p)

theorem normCanonical_gate {R : Type*} [CommRing R] (s : Rank32.Shape) (u : Fin 25→R) (p : Fin 33→R) : normGatePart33 (normCanonicalInput s u p)=u := by
  funext i; exact Fin.append_left u _ i

theorem normCanonical_read {R : Type*} [CommRing R] (s : Rank32.Shape) (u : Fin 25→R) (p : Fin 33→R) : normReadPart33 (normCanonicalInput s u p)=normPivotRead s u p := by
  funext i; exact Fin.append_right u _ i

theorem normPivot_output (s : Rank32.Shape) (u : Fin 25→ℝ) (c : Fin 8→ℝ) :
    normIncidence33 s (Fin.append u c) ∘ normPivotIndex s = normPivotMatrix s u *ᵥ c := by
  funext i
  have hu : normGatePart33 (Fin.append u c)=u := by funext j; exact Fin.append_left u c j
  have hc : normReadPart33 (Fin.append u c)=c := by funext j; exact Fin.append_right u c j
  change (normOutput33 s (Fin.append u c)).coeff (normPivotIndex s i).val = _
  rw [normOutput33,hu,hc,finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul,Matrix.mulVec,dotProduct,normPivotMatrix]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem normCanonical_pivot (s : Rank32.Shape) (u : Fin 25→ℝ) (p : Point33) :
    normIncidence33 s (normCanonicalInput s u p) ∘ normPivotIndex s = p ∘ normPivotIndex s := by
  rw [normCanonicalInput,normPivot_output,normPivotRead,Matrix.mulVec_mulVec,Matrix.mul_adjugate,normPivotMatrix_det,one_smul,Matrix.one_mulVec]

theorem normPivotRead_unique (s : Rank32.Shape) (u : Fin 25→ℝ) (p : Point33) (c : Fin 8→ℝ)
    (h : normIncidence33 s (Fin.append u c) ∘ normPivotIndex s = p ∘ normPivotIndex s) : normPivotRead s u p=c := by
  rw [normPivot_output] at h
  rw [normPivotRead,←h,Matrix.mulVec_mulVec,Matrix.adjugate_mul,normPivotMatrix_det,one_smul,Matrix.one_mulVec]

def normResidual33 (s : Rank32.Shape) (p : Point33) (u : Fin 25→ℝ) : Point33 :=
  normIncidence33 s (normCanonicalInput s u p)-p

theorem normResidual33_pivot_zero (s : Rank32.Shape) (p : Point33) (u : Fin 25→ℝ) (j : Fin 8) : normResidual33 s p u (normPivotIndex s j)=0 := by
  change normIncidence33 s (normCanonicalInput s u p) (normPivotIndex s j)-p (normPivotIndex s j)=0
  exact sub_eq_zero.mpr (congrFun (normCanonical_pivot s u p) j)

theorem normIncidence33_span (s : Rank32.Shape) (u : Fin 25→ℝ) (c : Fin 8→ℝ) :
    normIncidence33 s (Fin.append u c) = ∑ j : Fin 8,c j • normBasis25 s u j := by
  funext k
  have hu : normGatePart33 (Fin.append u c)=u := by funext j; exact Fin.append_left u c j
  have hc : normReadPart33 (Fin.append u c)=c := by funext j; exact Fin.append_right u c j
  change (normOutput33 s (Fin.append u c)).coeff k.val = _
  rw [normOutput33,hu,hc,finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul,normBasis25R_real,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normBasis25,polyToE32,LinearMap.coe_mk,AddHom.coe_mk]

theorem normResidual33_zero_iff (s : Rank32.Shape) (p : Point33) (u : Fin 25→ℝ) :
    normResidual33 s p u=0 ↔ matVec33 (normProj25 s u) p=p := by
  rw [←mem_subspaceOfProj_iff,normProj25_subspace]
  constructor
  · intro h
    have hh : normIncidence33 s (Fin.append u (normPivotRead s u p))=p := sub_eq_zero.mp h
    rw [normIncidence33_span] at hh
    rw [←hh]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  · intro hp
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
    have he : normIncidence33 s (Fin.append u c)=p := (normIncidence33_span s u c).trans hc
    have hr := normPivotRead_unique s u p c (congrArg (fun t : Point33 => t ∘ normPivotIndex s) he)
    unfold normResidual33 normCanonicalInput
    rw [hr,he,sub_self]

theorem normResidual33_collar_iff (s : Rank32.Shape) (p : Point33) (u : Fin 25→ℝ) (hp : 0<p (Fin.last 32)) :
    normResidual33 s p u=0 ↔ collarSection p (normProj25 s u)=0 := by
  have hG : normProj25 s u∈Gr8 := by
    obtain ⟨hfr,_⟩ := span_gramSchmidt8 (linearIndependent_normBasis25 s u)
    exact ⟨gramSchmidt8 (normBasis25 s u),hfr,rfl⟩
  rw [normResidual33_zero_iff]
  exact (collarSection_zero_iff hp hG).1.symm
#print axioms normCanonical_pivot
#print axioms normResidual33_collar_iff
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.NormResidualPolynomial
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 2000000

theorem normPivotMatrix_map {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T) (s : Rank32.Shape) (u : Fin 25→R) :
    (normPivotMatrix s u).map f=normPivotMatrix s (f ∘ u) := by
  ext i j
  change f ((normBasis25R s u j).coeff (normPivotIndex s i).val)=_
  rw [←Polynomial.coeff_map,normBasis25R_map]
  rfl

theorem normPivotRead_map {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T) (s : Rank32.Shape) (u : Fin 25→R) (p : Fin 33→R) :
    f ∘ normPivotRead s u p=normPivotRead s (f ∘ u) (f ∘ p) := by
  funext i
  change f (((normPivotMatrix s u).adjugate *ᵥ (p ∘ normPivotIndex s)) i)=_
  rw [RingHom.map_mulVec]
  have hm := f.map_adjugate (normPivotMatrix s u)
  change ((normPivotMatrix s u).adjugate).map f=(normPivotMatrix s u |>.map f).adjugate at hm
  rw [hm,normPivotMatrix_map]
  rfl

theorem normCanonicalInput_map {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T) (s : Rank32.Shape) (u : Fin 25→R) (p : Fin 33→R) :
    f ∘ normCanonicalInput s u p=normCanonicalInput s (f ∘ u) (f ∘ p) := by
  funext j
  refine Fin.addCases (m:=25) (n:=8) (fun i=>?_) (fun i=>?_) j
  · change f (normCanonicalInput s u p (Fin.castAdd 8 i))=normCanonicalInput s (f ∘ u) (f ∘ p) (Fin.castAdd 8 i)
    exact (congrArg f (congrFun (normCanonical_gate s u p) i)).trans (congrFun (normCanonical_gate s (f ∘ u) (f ∘ p)) i).symm
  · change f (normCanonicalInput s u p (Fin.natAdd 25 i))=normCanonicalInput s (f ∘ u) (f ∘ p) (Fin.natAdd 25 i)
    exact (congrArg f (congrFun (normCanonical_read s u p) i)).trans ((congrFun (normPivotRead_map f s u p) i).trans (congrFun (normCanonical_read s (f ∘ u) (f ∘ p)) i).symm)

def normCanonicalPolys (s : Rank32.Shape) (p : Point33) : Fin 33→MvPolynomial (Fin 25) ℝ :=
  normCanonicalInput s MvPolynomial.X (MvPolynomial.C ∘ p)

theorem normCanonicalPolys_eval (s : Rank32.Shape) (p : Point33) (u : Fin 25→ℝ) :
    (fun j => MvPolynomial.eval u (normCanonicalPolys s p j))=normCanonicalInput s u p := by
  have h := normCanonicalInput_map (MvPolynomial.eval u) s (MvPolynomial.X : Fin 25→MvPolynomial (Fin 25) ℝ) (MvPolynomial.C ∘ p)
  have hu : MvPolynomial.eval u ∘ (MvPolynomial.X : Fin 25→MvPolynomial (Fin 25) ℝ)=u := funext (fun j=>MvPolynomial.eval_X j)
  have hp : MvPolynomial.eval u ∘ ((MvPolynomial.C : ℝ→+*MvPolynomial (Fin 25) ℝ) ∘ p)=p := funext (fun j=>MvPolynomial.eval_C (p j))
  rw [hu,hp] at h
  exact h

theorem strictRealPolynomial_exists {σ : Type*} [Fintype σ] (u : σ→ℝ) (q : MvPolynomial σ ℝ) :
    ∃ D : (σ→ℝ)→L[ℝ]ℝ, HasStrictFDerivAt (fun x : σ→ℝ=>MvPolynomial.eval x q) D u := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,by simpa only [eval_C] using (hasStrictFDerivAt_const a u)⟩
  | add f g hf hg =>
    obtain ⟨F,hF⟩:=hf
    obtain ⟨G,hG⟩:=hg
    exact ⟨F+G,by simpa only [Pi.add_def,map_add] using hF.add hG⟩
  | mul_X f i hf =>
    obtain ⟨F,hF⟩:=hf
    let G : (σ→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj i
    have hG : HasStrictFDerivAt (fun x : σ→ℝ=>x i) G u:=G.hasStrictFDerivAt
    exact ⟨_,by simpa only [Pi.mul_def,map_mul,eval_X] using hF.mul hG⟩

theorem normCanonicalInput_differivative (s : Rank32.Shape) (p : Point33) (u : Fin 25→ℝ) :
    ∃ W : (Fin 25→ℝ)→L[ℝ]Point33, HasStrictFDerivAt (fun v=>normCanonicalInput s v p) W u := by
  choose W hW using fun k : Fin 33=>strictRealPolynomial_exists u (normCanonicalPolys s p k)
  have h : HasStrictFDerivAt (fun v k=>MvPolynomial.eval v (normCanonicalPolys s p k)) (ContinuousLinearMap.pi W) u := hasStrictFDerivAt_pi'.mpr hW
  have he : (fun v k=>MvPolynomial.eval v (normCanonicalPolys s p k))=(fun v=>normCanonicalInput s v p) := funext (normCanonicalPolys_eval s p)
  rw [he] at h
  exact ⟨_,h⟩
#print axioms normCanonicalInput_differivative
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source DropUnion.NormResidualTransverse
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 2000000
abbrev GatePoint25 := Fin 25→ℝ
abbrev Nonpivot25 (s : Rank32.Shape) := {j : Fin 33 // j ∉ Set.range (normPivotIndex s)}
noncomputable instance normNonpivotFintype (s : Rank32.Shape) : Fintype (Nonpivot25 s) := Fintype.ofFinite _

theorem normNonpivot_card (s : Rank32.Shape) : Fintype.card (Nonpivot25 s)=25 := by
  classical
  let : Fintype (Set.range (normPivotIndex s)) := Fintype.ofFinite _
  have hc : Fintype.card (Set.range (normPivotIndex s))=8 := (Fintype.card_congr (Equiv.ofInjective _ (normPivotIndex_injective s))).symm.trans (Fintype.card_fin 8)
  change Fintype.card {j : Fin 33 // ¬ j ∈ Set.range (normPivotIndex s)}=25
  rw [Fintype.card_subtype_compl,hc,Fintype.card_fin]

def normResidual25 (s : Rank32.Shape) (p : Point33) (u : GatePoint25) : Nonpivot25 s→ℝ := fun j=>normResidual33 s p u j.val

theorem normResidual25_zero_iff (s : Rank32.Shape) (p : Point33) (u : GatePoint25) : normResidual25 s p u=0 ↔ normResidual33 s p u=0 := by
  constructor
  · intro h; funext i
    by_cases hi : i∈Set.range (normPivotIndex s)
    · obtain ⟨j,rfl⟩:=hi
      exact normResidual33_pivot_zero s p u j
    · exact congrFun h ⟨i,hi⟩
  · intro h; funext i; exact congrFun h i.val

theorem normResidual25_collar_iff (s : Rank32.Shape) (p : Point33) (u : GatePoint25) (hp : 0<p (Fin.last 32)) :
    normResidual25 s p u=0 ↔ collarSection p (normProj25 s u)=0 := by
  rw [normResidual25_zero_iff,normResidual33_collar_iff s p u hp]

theorem normCanonical_derivative_gate (s : Rank32.Shape) (p : Point33) (u : GatePoint25) (W : GatePoint25→L[ℝ]Point33)
    (hW : HasStrictFDerivAt (fun v=>normCanonicalInput s v p) W u) (i : Fin 25) (v : GatePoint25) : W v (Fin.castAdd 8 i)=v i := by
  let q : Point33→L[ℝ]ℝ := ContinuousLinearMap.proj (Fin.castAdd 8 i)
  have h := q.hasStrictFDerivAt.comp u hW
  have he : (fun x=>q (normCanonicalInput s x p))=(fun x : GatePoint25=>x i) := by
    funext x
    exact congrFun (normCanonical_gate s x p) i
  rw [he] at h
  have hh := h.hasFDerivAt.unique (ContinuousLinearMap.proj i : GatePoint25→L[ℝ]ℝ).hasFDerivAt
  exact DFunLike.congr_fun hh v

theorem normResidual_derivative_pivot (s : Rank32.Shape) (p : Point33) (u : GatePoint25) (D : GatePoint25→L[ℝ]Point33)
    (hD : HasStrictFDerivAt (normResidual33 s p) D u) (i : Fin 8) (v : GatePoint25) : D v (normPivotIndex s i)=0 := by
  let q : Point33→L[ℝ]ℝ := ContinuousLinearMap.proj (normPivotIndex s i)
  have h := q.hasStrictFDerivAt.comp u hD
  have he : (fun x=>q (normResidual33 s p x))=(fun _ : GatePoint25=>(0:ℝ)) := funext (fun x=>normResidual33_pivot_zero s p x i)
  rw [he] at h
  have hh := h.hasFDerivAt.unique (hasStrictFDerivAt_const (0:ℝ) u).hasFDerivAt
  exact DFunLike.congr_fun hh v

theorem normResidual25_transverse (s : Rank32.Shape) (p : Point33) (u : GatePoint25)
    (hi : AlgebraicIndependent ℚ p) (hz : normResidual25 s p u=0) :
    ∃ A : GatePoint25 ≃L[ℝ] (Nonpivot25 s→ℝ), HasStrictFDerivAt (normResidual25 s p) A.toContinuousLinearMap u := by
  classical
  have he : normIncidence33 s (normCanonicalInput s u p)=p := sub_eq_zero.mp ((normResidual25_zero_iff s p u).mp hz)
  obtain ⟨L,hL⟩ := strictNormIncidence33 s (normCanonicalInput s u p) (he.symm ▸ hi)
  obtain ⟨W,hW⟩ := normCanonicalInput_differivative s p u
  let D := L.toContinuousLinearMap.comp W
  have hD : HasStrictFDerivAt (normResidual33 s p) D u := (hL.comp u hW).sub_const p
  let A : GatePoint25→L[ℝ](Nonpivot25 s→ℝ) := ContinuousLinearMap.pi (fun j => (ContinuousLinearMap.proj j.val : Point33→L[ℝ]ℝ).comp D)
  have hA : HasStrictFDerivAt (normResidual25 s p) A u := by
    apply hasStrictFDerivAt_pi'.mpr
    intro j
    exact (ContinuousLinearMap.proj j.val : Point33→L[ℝ]ℝ).hasStrictFDerivAt.comp u hD
  have hker : ∀ v : GatePoint25, A v=0 → v=0 := by
    intro v hv
    have hDv : D v=0 := by
      funext j
      by_cases hj : j∈Set.range (normPivotIndex s)
      · obtain ⟨i,rfl⟩:=hj
        exact normResidual_derivative_pivot s p u D hD i v
      · exact congrFun hv ⟨j,hj⟩
    have hWv : W v=0 := by
      change L (W v)=0 at hDv
      exact L.injective (hDv.trans (map_zero L).symm)
    funext i
    rw [←normCanonical_derivative_gate s p u W hW i v,hWv]
    rfl
  have hAI : Function.Injective A := by
    intro a b h
    have h' : A (a-b)=0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (hker _ h')
  have hdim : Module.finrank ℝ GatePoint25=Module.finrank ℝ (Nonpivot25 s→ℝ) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,normNonpivot_card]
  let e : GatePoint25 ≃L[ℝ](Nonpivot25 s→ℝ) :=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hAI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hAI⟩).toContinuousLinearEquiv
  exact ⟨e,hA⟩
#print axioms normResidual25_collar_iff
#print axioms normResidual25_transverse
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8
