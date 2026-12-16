import MAISHermiteQuery
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import MAISRealSignature
import Mathlib.Tactic

/-! O4 v2, §5.3. Trace in a nonreduced factor, without a squarefree hypothesis.
A real residue contributes precisely one sign. If i lifts modulo
nilpotents, multiplication by its lift reverses the trace form up
to nilpotent trace, so the signature vanishes. -/

open scoped BigOperators Classical
open MAIS.RealSignature QuadraticMap SignType Module
namespace MAIS.O4.V2.Trace
noncomputable section

variable {M A : Type*} [AddCommGroup M] [Module ℝ M]
variable [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

theorem zero_form (M : Type*) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] :
    HasSignature (0 : QuadraticForm ℝ M) 0 := by
  let w : Fin (finrank ℝ M) → ℝ := 0
  have hw : diagonalSignature w = 0 := by simp [diagonalSignature,w]
  rw [← hw]
  apply hasSignature_of_isometry _ (hasSignature_weightedSumSquares w)
  exact { (Module.finBasis ℝ M).equivFun with map_app' := fun x => by simp [w] }

theorem neg_signature {Q : QuadraticForm ℝ M} {s : ℤ}
    (h : HasSignature Q s) : HasSignature (-Q) (-s) := by
  obtain ⟨n,w,⟨e⟩,rfl⟩ := h
  have he : diagonalSignature (-w) = -(diagonalSignature w) := by
    simp [diagonalSignature, Left.sign_neg, Finset.sum_neg_distrib]
  rw [← he]
  apply hasSignature_of_isometry _ (hasSignature_weightedSumSquares (-w))
  refine {e.toLinearEquiv with map_app' := ?_}
  intro x
  change weightedSumSquares ℝ (-w) (e x) = -(Q x)
  rw [← e.map_app x]
  simp only [weightedSumSquares_apply,smul_eq_mul,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ A] in
theorem nil_trace {a : A} (ha : IsNilpotent a) : Algebra.trace ℝ A a = 0 :=
  isNilpotent_iff_eq_zero.mp (Algebra.trace_isNilpotent_of_isNilpotent ha)

theorem complex_factor (g u : A) (hu : IsNilpotent (u*u + 1)) :
    HasSignature (weightedTrace g) 0 := by
  have hu2 : IsUnit (u*u) := by simpa using hu.isUnit_sub_one
  have hu' : IsUnit u := isUnit_of_mul_isUnit_left hu2
  let e : A ≃ₗ[ℝ] A := LinearEquiv.ofBijective (LinearMap.mulLeft ℝ u)
    (show Function.Bijective (u * ·) from IsUnit.isUnit_iff_mulLeft_bijective.mp hu')
  obtain ⟨s,hs⟩ := exists_hasSignature (weightedTrace g)
  have he : (weightedTrace g).IsometryEquiv (-weightedTrace g) := by
    refine {e with map_app' := ?_}
    intro x
    change -(Algebra.trace ℝ A (g * (u*x) * (u*x))) = Algebra.trace ℝ A (g*x*x)
    have hn : IsNilpotent (g*(u*x)*(u*x) + g*x*x) := by
      rw [show g*(u*x)*(u*x) + g*x*x = (u*u+1)*(g*x*x) by ring]
      exact (Commute.all _ _).isNilpotent_mul_right hu
    have hh := nil_trace hn
    rw [map_add] at hh
    linarith
  have ho := hs.unique (hasSignature_of_isometry he (neg_signature hs))
  have hz : s = 0 := by omega
  exact hz ▸ hs

def realSplit (f : A →ₐ[ℝ] ℝ) :
    A ≃ₗ[ℝ] ℝ × LinearMap.ker f.toLinearMap where
  toFun x := (f x, ⟨x - algebraMap ℝ A (f x), by simp⟩)
  invFun p := algebraMap ℝ A p.1 + p.2
  left_inv x := by simp
  right_inv p := by
    have hp : f p.2 = 0 := p.2.prop
    ext <;> simp [hp]
  map_add' x y := by ext <;> simp; abel
  map_smul' r x := by ext <;> simp [Algebra.smul_def,mul_sub]

theorem real_trace (f : A →ₐ[ℝ] ℝ) (hn : ∀ x, f x = 0 → IsNilpotent x) (x : A) :
    Algebra.trace ℝ A x = (finrank ℝ A : ℝ) * f x := by
  have hh := nil_trace (hn (x - algebraMap ℝ A (f x)) (by simp))
  rw [map_sub, Algebra.trace_algebraMap, nsmul_eq_mul] at hh
  exact sub_eq_zero.mp hh

theorem real_factor (g : A) (f : A →ₐ[ℝ] ℝ) (hn : ∀ x, f x = 0 → IsNilpotent x) :
    HasSignature (weightedTrace g) (sign (f g) : ℤ) := by
  letI : Nontrivial A := Function.Surjective.nontrivial
    (show Function.Surjective f from fun y => ⟨algebraMap ℝ A y, by simp⟩)
  have hd : (0:ℝ) < finrank ℝ A := by exact_mod_cast (finrank_pos : 0 < finrank ℝ A)
  have hh := (hasSignature_weightedTrace_real ((finrank ℝ A : ℝ) * f g)).prod
    (zero_form (LinearMap.ker f.toLinearMap))
  rw [sign_mul,sign_pos hd,one_mul,add_zero] at hh
  apply hasSignature_of_isometry _ hh
  refine { realSplit f with map_app' := ?_}
  intro x
  rw [QuadraticMap.prod_apply]
  change Algebra.trace ℝ ℝ (((finrank ℝ A : ℝ) * f g) * f x * f x) + 0 =
    Algebra.trace ℝ A (g * x * x)
  rw [real_trace f hn]
  simp [mul_assoc]

#print axioms real_factor
#print axioms complex_factor
end
end MAIS.O4.V2.Trace

/-! For a finite-dimensional local real algebra, the signature sum over
distinct real characters is independent of all nilpotent multiplicities. -/
open scoped BigOperators Classical
open MAIS.RealSignature Module IsLocalRing SignType
namespace MAIS.O4.V2.Trace
noncomputable section

variable (A : Type) [CommRing A] [Algebra ℝ A]

def Characters : Prop :=
  ∃ s : Finset (A →ₐ[ℝ] ℝ), (∀ f, f ∈ s) ∧ ∀ g : A,
    HasSignature (weightedTrace g) (∑ f ∈ s, (sign (f g) : ℤ))

variable [FiniteDimensional ℝ A] [IsLocalRing A]

theorem residue_nil (x : A) (hx : residue A x = 0) : IsNilpotent x := by
  haveI : IsArtinianRing A := isArtinian_of_tower ℝ inferInstance
  rw [residue_eq_zero_iff, ← jacobson_eq_maximalIdeal _ bot_ne_top,
    IsArtinianRing.jacobson_eq_radical] at hx
  exact (show x ∈ nilradical A from hx)

theorem local_characters : Characters A := by
  have h0 (f : A →ₐ[ℝ] ℝ) (x : A) (hx : residue A x = 0) : f x = 0 :=
    isNilpotent_iff_eq_zero.mp ((residue_nil A x hx).map f)
  rcases Real.nonempty_algEquiv_or (ResidueField A) with ⟨⟨e⟩⟩|⟨⟨e⟩⟩
  · let f : A →ₐ[ℝ] ℝ := e.toAlgHom.comp (IsScalarTower.toAlgHom ℝ A (ResidueField A))
    have h (x : A) (hx : f x = 0) : residue A x = 0 :=
      e.injective (show e (residue A x) = e 0 by rw [map_zero]; exact hx)
    refine ⟨{f},?_,fun g => by
      rw [Finset.sum_singleton]
      exact real_factor g f (fun x hx => residue_nil A x (h x hx))⟩
    intro l
    rw [Finset.mem_singleton]
    ext x
    have hd := h0 l _ (h (x - algebraMap ℝ A (f x)) (by simp))
    simpa [sub_eq_zero] using hd
  · obtain ⟨u,hu⟩ := residue_surjective (R:=A) (e.symm Complex.I)
    have h : residue A (u*u+1) = 0 := by
      rw [map_add,map_mul,map_one,hu,← map_mul,Complex.I_mul_I,map_neg,map_one,neg_add_cancel]
    refine ⟨∅,?_,fun g => by
      rw [Finset.sum_empty]
      exact complex_factor g u (residue_nil A _ h)⟩
    intro l
    have hc := h0 l _ h
    rw [map_add,map_mul,map_one] at hc
    nlinarith [sq_nonneg (l u)]

#print axioms residue_nil
#print axioms local_characters

end
end MAIS.O4.V2.Trace

/-! Multiplicities disappear locally, and the distinct real characters
  on a finite direct product are the disjoint union of those on its factors. -/
open scoped BigOperators Classical
open MAIS.RealSignature Module SignType
namespace MAIS.O4.V2.Trace
noncomputable section

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

theorem transfer (e : A ≃ₐ[ℝ] B) (hb : Characters B) : Characters A := by
  obtain ⟨s,he,hf⟩ := hb
  let p : (B →ₐ[ℝ] ℝ) → (A →ₐ[ℝ] ℝ) := fun f => f.comp e.toAlgHom
  have hp : Function.Injective p := by
    intro f g h
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact DFunLike.congr_fun h y
  refine ⟨s.image p,fun f => Finset.mem_image.mpr ⟨f.comp e.symm.toAlgHom,he _,?_⟩,?_⟩
  · ext x
    simp [p]
  · intro g
    rw [Finset.sum_image hp.injOn]
    exact hasSignature_of_isometry (weightedTrace_isometryOfAlgEquiv e g) (hf (e g))

theorem prod_classify (f : A × B →ₐ[ℝ] ℝ) :
    (∃ l : A →ₐ[ℝ] ℝ, l.comp (AlgHom.fst ℝ A B) = f) ∨
    (∃ r : B →ₐ[ℝ] ℝ, r.comp (AlgHom.snd ℝ A B) = f) := by
  have h : f (1,0) + f (0,1) = 1 := by
    rw [← map_add,show ((1,0) : A × B) + (0,1) = 1 by ext <;> simp,map_one]
  have hm : f (1,0) * f (0,1) = 0 := by
    rw [← map_mul,show ((1,0) : A × B) * (0,1) = 0 by ext <;> simp,map_zero]
  rcases mul_eq_zero.mp hm with h0|h0
  · have h1 : f (0,1) = 1 := by simpa [h0] using h
    have hz (x : A × B) : f (0,x.2) = f x := by
      rw [show ((0,x.2) : A × B) = x*(0,1) by ext <;> simp,map_mul,h1,mul_one]
    right
    let r : B →ₐ[ℝ] ℝ := {
      toFun := fun b => f (0,b)
      map_zero' := map_zero f
      map_one' := h1
      map_add' := fun a b => by simpa using map_add f (0,a) (0,b)
      map_mul' := fun a b => by simpa using map_mul f (0,a) (0,b)
      commutes' := fun s => (hz (algebraMap ℝ (A × B) s)).trans (f.commutes s) }
    exact ⟨r,AlgHom.ext hz⟩
  · have h1 : f (1,0) = 1 := by simpa [h0] using h
    have hz (x : A × B) : f (x.1,0) = f x := by
      rw [show ((x.1,0) : A × B) = x*(1,0) by ext <;> simp,map_mul,h1,mul_one]
    left
    let l : A →ₐ[ℝ] ℝ := {
      toFun := fun a => f (a,0)
      map_zero' := map_zero f
      map_one' := h1
      map_add' := fun a b => by simpa using map_add f (a,0) (b,0)
      map_mul' := fun a b => by simpa using map_mul f (a,0) (b,0)
      commutes' := fun s => (hz (algebraMap ℝ (A × B) s)).trans (f.commutes s) }
    exact ⟨l,AlgHom.ext hz⟩

theorem product [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (ha : Characters A) (hb : Characters B) : Characters (A × B) := by
  obtain ⟨s,hs,hs'⟩ := ha
  obtain ⟨t,ht,ht'⟩ := hb
  let l : (A →ₐ[ℝ] ℝ) → (A × B →ₐ[ℝ] ℝ) := fun f => f.comp (AlgHom.fst ℝ A B)
  let r : (B →ₐ[ℝ] ℝ) → (A × B →ₐ[ℝ] ℝ) := fun f => f.comp (AlgHom.snd ℝ A B)
  have hl : Function.Injective l := by
    intro f g h; exact AlgHom.ext fun x => DFunLike.congr_fun h (x,0)
  have hr : Function.Injective r := by
    intro f g h; exact AlgHom.ext fun x => DFunLike.congr_fun h (0,x)
  have hd : Disjoint (s.image l) (t.image r) := by
    rw [Finset.disjoint_left]
    intro f hfs hft
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hfs
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp hft
    have he' : k 0 = g 1 := DFunLike.congr_fun he (1,0)
    simp at he'
  refine ⟨s.image l ∪ t.image r,?_,?_⟩
  · intro f
    rw [Finset.mem_union]
    rcases prod_classify f with ⟨g,hg⟩|⟨g,hg⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨g,hs g,hg⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨g,ht g,hg⟩)
  · intro g
    rw [Finset.sum_union hd,Finset.sum_image hl.injOn,Finset.sum_image hr.injOn]
    exact hasSignature_weightedTrace_prod g (hs' _) (ht' _)

theorem empty (A : Type) [CommRing A] [Algebra ℝ A] [Subsingleton A] :
    Characters A := by
  refine ⟨∅,fun f => ?_,fun g => ?_⟩
  · have hd := congrArg f (Subsingleton.elim (0:A) 1)
    simp at hd
  · rw [Finset.sum_empty]
    have h : weightedTrace g = 0 := by
      ext x
      rw [Subsingleton.elim x 0]
      simp
    rw [h]
    exact zero_form A

theorem family {ι : Type} [Finite ι] :
    ∀ (R : ι → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℝ (R i)]
      [∀ i, FiniteDimensional ℝ (R i)], (∀ i, Characters (R i)) → Characters (∀ i, R i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro R _ _ _ h
    apply transfer (B := ∀ i, R (e i))
      { (RingEquiv.piCongrLeft R e).symm with commutes' := fun _ => rfl }
    exact ih (fun i => R (e i)) (fun i => h (e i))
  | h_empty =>
    intro R _ _ _ _
    exact empty _
  | h_option ih =>
    intro R _ _ _ h
    apply transfer (B := R none × ∀ i, R (some i))
      { RingEquiv.piOptionEquivProd (R:=R) with commutes' := fun _ => rfl }
    exact product (h none) (ih (fun i => R (some i)) (fun i => h (some i)))

theorem all_characters (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] :
    Characters A := by
  haveI : IsArtinianRing A := isArtinian_of_tower ℝ inferInstance
  haveI : DiscreteTopology (PrimeSpectrum A) :=
    PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr
      ⟨inferInstance, Ring.krullDimLE_zero_iff.mpr
        (fun I => (IsArtinianRing.isPrime_iff_isMaximal I).mp)⟩
  let R (i : MaximalSpectrum A) := Localization.AtPrime i.asIdeal
  haveI : ∀ i, FiniteDimensional ℝ (R i) := by
    intro i
    exact Module.Finite.of_surjective (IsScalarTower.toAlgHom ℝ A (R i)).toLinearMap
      (IsArtinianRing.localization_surjective i.asIdeal.primeCompl (R i))
  apply transfer (B:=MaximalSpectrum.PiLocalization A)
    { MaximalSpectrum.toPiLocalizationEquiv A with commutes' := ?_ }
  · exact family R (fun i => local_characters _)
  · intro r
    funext i
    exact (IsScalarTower.algebraMap_apply ℝ A (R i) r).symm

#print axioms product
#print axioms family
#print axioms all_characters

end
end MAIS.O4.V2.Trace

/-! The multivariate real-root trace theorem, including nonradical ideals.
  Points are counted as tuples, once each, with every guard evaluated at
  the same tuple. The entries are diagonal coefficients of multiplication
  in the supplied basis of the quotient algebra. -/
open scoped BigOperators Classical
open MAIS.RealSignature Module SignType MvPolynomial QuadraticMap
namespace MAIS.O4.V2.Trace
noncomputable section

variable {ι κ : Type} {A : Type} [CommRing A] [Algebra ℝ A]
variable [Fintype κ] [DecidableEq κ]

def hermite (b : Basis κ ℝ A) (g : A) : Matrix κ κ ℝ :=
  fun i j => ∑ k, b.repr (g * b i * b j * b k) k

def traceIso (b : Basis κ ℝ A) (g : A) :
    (weightedTrace g).IsometryEquiv (hermite b g).toBilin'.toQuadraticMap := by
  let B := (Algebra.traceForm ℝ A).comp (LinearMap.mulLeft ℝ g) LinearMap.id
  have hB : BilinForm.toMatrix b B = hermite b g := by
    ext i j
    rw [BilinForm.toMatrix_apply]
    change Algebra.trace ℝ A (g * b i * b j) = ∑ k, b.repr (g * b i * b j * b k) k
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul]
  refine { b.equivFun with map_app' := ?_ }
  intro x
  change (hermite b g).toBilin' (b.equivFun x) (b.equivFun x) = B x x
  rw [← hB, Matrix.toBilin'_apply']
  simpa using BilinForm.dotProduct_toMatrix_mulVec b B (b.equivFun x) (b.equivFun x)

variable (I : Ideal (MvPolynomial ι ℝ))

abbrev Coord (I : Ideal (MvPolynomial ι ℝ)) := MvPolynomial ι ℝ ⧸ I

def point (f : Coord I →ₐ[ℝ] ℝ) : ι → ℝ :=
  f.comp (Ideal.Quotient.mkₐ ℝ I) ∘ X

theorem evaluation (f : Coord I →ₐ[ℝ] ℝ) (p : MvPolynomial ι ℝ) :
    f (Ideal.Quotient.mk I p) = aeval (point I f) p :=
  DFunLike.congr_fun (aeval_unique (f.comp (Ideal.Quotient.mkₐ ℝ I))) p

theorem point_injective : Function.Injective (point I) := by
  intro f g h
  apply AlgHom.ext
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [evaluation,evaluation,h]

theorem point_range (x : ι → ℝ) :
    x ∈ Set.range (point I) ↔ ∀ p ∈ I, aeval x p = 0 := by
  constructor
  · rintro ⟨f,rfl⟩ p hp
    rw [← evaluation, Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  · intro hx
    refine ⟨Ideal.Quotient.liftₐ I (aeval x) hx,?_⟩
    ext i
    simp only [point,Ideal.Quotient.liftₐ_comp,Function.comp_apply,aeval_X]

theorem multivariate_hermite (b : Basis κ ℝ (Coord I)) :
    ∃ roots : Finset (ι → ℝ), (∀ x, x ∈ roots ↔ ∀ p ∈ I, aeval x p = 0) ∧
      ∀ g : MvPolynomial ι ℝ,
       HasSignature (hermite b (Ideal.Quotient.mk I g)).toBilin'.toQuadraticMap
         (∑ x ∈ roots, (sign (aeval x g) : ℤ)) := by
  haveI : FiniteDimensional ℝ (Coord I) := FiniteDimensional.of_fintype_basis b
  obtain ⟨s,hs,hg⟩ := all_characters (Coord I)
  refine ⟨s.image (point I),fun x => ?_,fun g => ?_⟩
  · rw [Finset.mem_image,← point_range]
    exact ⟨fun ⟨f,_,hf⟩ => ⟨f,hf⟩,fun ⟨f,hf⟩ => ⟨f,hs f,hf⟩⟩
  · rw [Finset.sum_image (point_injective I).injOn]
    simp_rw [← evaluation]
    exact hasSignature_of_isometry (traceIso b _).symm (hg _)

#print axioms multivariate_hermite
end
end MAIS.O4.V2.Trace

/-! Weak and strict guards on the same real tuple, via trace signatures.
    Reconstruct each sign class exactly. Positivity on any accepted class
    is equivalent to existence of a common admissible real solution. -/
open scoped BigOperators Classical
open MAIS.RealSignature Module SignType MvPolynomial
open MAIS.PolynomialSigns MAIS.SymmetricElimination
namespace MAIS.O4.V2.Trace
noncomputable section

variable {ι J : Type} {d : ℕ} {I : Ideal (MvPolynomial ι ℝ)} [Fintype J] [DecidableEq J]

theorem hermite_symm (b : Basis (Fin d) ℝ (Coord I)) (g : Coord I) :
    (hermite b g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,hermite,mul_right_comm g (b i) (b j)]

def pattern (p : J → MvPolynomial ι ℝ) (x : ι → ℝ) (j : J) := sign (aeval x (p j))

def query (b : Basis (Fin d) ℝ (Coord I)) (g : MvPolynomial ι ℝ) : ℚ :=
  (matrixSignature (hermite b (Ideal.Quotient.mk I g)) : ℚ)

def count (b : Basis (Fin d) ℝ (Coord I)) (p : J → MvPolynomial ι ℝ)
    (s : J → SignType) : ℚ :=
  ∑ e : J → Fin 3, (∏ i, indicatorCoeff (s i) (e i)) *
      query b (∏ i, p i ^ (e i).val)

theorem counts (b : Basis (Fin d) ℝ (Coord I)) (p : J → MvPolynomial ι ℝ) :
    ∃ roots : Finset (ι → ℝ), (∀ x, x ∈ roots ↔ ∀ g ∈ I, aeval x g = 0) ∧
      ∀ s : J → SignType, count b p s = ((roots.filter (fun x => pattern p x = s)).card : ℚ) := by
  obtain ⟨rs,hr,hq⟩ := multivariate_hermite I b
  have hv (g : MvPolynomial ι ℝ) :
      query b g = ∑ x ∈ rs, (sign (aeval x g) : ℚ) := by
    have he := (hasSignature_matrixSignature _ (hermite_symm b (Ideal.Quotient.mk I g))).unique (hq g)
    rw [query,he,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases sign (aeval x g) <;> norm_num [SignType.cast]
  refine ⟨rs,hr,fun s => ?_⟩
  rw [count_signs_eq,count]
  apply Finset.sum_congr rfl
  intro e _
  rw [hv]
  congr 1
  unfold signPowerSum
  apply Finset.sum_congr rfl
  intro x _
  rw [map_prod]
  change (SignType.castHom : SignType →*₀ ℚ)
    ((signHom : ℝ →*₀ SignType) (∏ i, aeval x (p i ^ (e i).val))) = _
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (sign (aeval x (p i ^ (e i).val)) : ℚ) = _
  simp only [map_pow,sign_pow,SignType.coe_pow,pattern]

theorem feasible (b : Basis (Fin d) ℝ (Coord I)) (p : J → MvPolynomial ι ℝ)
    (ok : (J → SignType) → Prop) :
    (∃ x, (∀ g ∈ I, aeval x g = 0) ∧ ok (pattern p x)) ↔
      ∃ s, ok s ∧ 0 < count b p s := by
  obtain ⟨rs,hr,hc⟩ := counts b p
  have hm (s : J → SignType) : 0 < count b p s ↔ ∃ x, (∀ g ∈ I, aeval x g = 0) ∧ pattern p x = s := by
    rw [hc,Nat.cast_pos,Finset.card_pos]
    simp [Finset.Nonempty,hr]
  constructor
  · rintro ⟨x,hx,ho⟩
    exact ⟨_,ho,(hm _).mpr ⟨x,hx,rfl⟩⟩
  · rintro ⟨s,ho,hs⟩
    obtain ⟨x,hx,rfl⟩ := (hm s).mp hs
    exact ⟨x,hx,ho⟩

#print axioms counts
#print axioms feasible
end
end MAIS.O4.V2.Trace

/-! O4 v2 §5.3: specialization first, then decide the leading sign at 0+.
An identically zero specialization (including a degree drop to zero)
contributes the sign 0. The finite table shares a single neighborhood.
-/
open scoped BigOperators Classical Topology Polynomial
open Polynomial Filter Set SignType
namespace MAIS.O4.V2
noncomputable section

theorem first_coefficient (p : ℝ[X]) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), sign (p.eval d) = sign p.trailingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨r,hr⟩ := (X_pow_dvd_iff.mpr
    (show ∀ d < p.natTrailingDegree, p.coeff d = 0 from
      fun _ => coeff_eq_zero_of_lt_natTrailingDegree))
  have he : p.trailingCoeff = r.eval 0 := by
    rw [trailingCoeff,← coeff_zero_eq_eval_zero]
    calc
      p.coeff p.natTrailingDegree = (Polynomial.X ^ p.natTrailingDegree * r).coeff p.natTrailingDegree :=
        congrArg (fun z : ℝ[X] => z.coeff p.natTrailingDegree) hr
      _ = _ := by simpa using coeff_X_pow_mul r p.natTrailingDegree 0
  have hn : r.eval 0 ≠ 0 := he ▸ (trailingCoeff_nonzero_iff_nonzero.mpr hp)
  have hs : ∀ᶠ d in 𝓝 (0:ℝ), sign (r.eval d) = sign (r.eval 0) := by
    rcases hn.lt_or_gt with h|h
    · filter_upwards [r.continuous.continuousAt.eventually (gt_mem_nhds h)]
        with d hd using (sign_neg hd).trans (sign_neg h).symm
    · filter_upwards [r.continuous.continuousAt.eventually (lt_mem_nhds h)]
        with d hd using (sign_pos hd).trans (sign_pos h).symm
  filter_upwards [self_mem_nhdsWithin,hs.filter_mono nhdsWithin_le_nhds] with d hd hd'
  have hd0 : 0 < d := hd
  rw [he,hr,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,sign_mul,sign_pos (pow_pos hd0 _),one_mul,hd']

theorem simultaneous_first {ι : Type} [Finite ι] (p : ι → ℝ[X]) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, sign ((p i).eval d) = sign (p i).trailingCoeff :=
  eventually_all.mpr (fun i => first_coefficient (p i))

#print axioms simultaneous_first
end
end MAIS.O4.V2
