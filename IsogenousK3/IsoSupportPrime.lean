import IsoSupportStalks
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

/-! An associated point on a nonzero affine chart, and its nonzero germ. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace IsoSupport
universe u
variable {X : Scheme.{u}} {M : X.Modules} (U : X.affineOpens)

def affinePoint (p : PrimeSpectrum Γ(X,U)) : X := U.2.fromSpec p

theorem pointOf_mem (p : PrimeSpectrum Γ(X,U)) : affinePoint U p ∈ U.val := by
  have hx : affinePoint U p ∈ Set.range U.2.fromSpec := ⟨p,rfl⟩
  rwa [U.2.range_fromSpec] at hx

theorem pointOf_basic (p : PrimeSpectrum Γ(X,U)) (r : Γ(X,U)) :
    affinePoint U p ∈ X.basicOpen r ↔ r ∉ p.asIdeal := by
  change p ∈ (U.2.fromSpec ⁻¹ᵁ X.basicOpen r) ↔ _
  rw [U.2.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen _ _

def CyclicAt (p : PrimeSpectrum Γ(X,U)) (a : Γ(M,U)) : Prop :=
  ∀ r : Γ(X,U), r • a = 0 ↔ r ∈ p.asIdeal

theorem CyclicAt.nonzero {p : PrimeSpectrum Γ(X,U)} {a : Γ(M,U)}
    (ha : CyclicAt U p a) : a ≠ 0 := by
  intro h
  exact p.isPrime.one_notMem ((ha 1).mp (by rw [h, smul_zero]))

theorem cyclic_exists [IsLocallyNoetherian X] (M : X.Modules) [Nontrivial Γ(M,U)] :
    ∃ p : PrimeSpectrum Γ(X,U), ∃ a : Γ(M,U), CyclicAt U p a := by
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨P,hP⟩ := associatedPrimes.nonempty Γ(X,U) Γ(M,U)
  obtain ⟨hp,a,ha⟩ := isAssociatedPrime_iff.mp hP
  refine ⟨⟨P,hp⟩,a,?_⟩
  intro r
  change r • a = 0 ↔ r ∈ P
  rw [ha, Submodule.mem_colon_singleton, Submodule.mem_bot]

theorem CyclicAt.germ_ne_zero (hm : Coherent M) {p : PrimeSpectrum Γ(X,U)}
    {a : Γ(M,U)} (ha : CyclicAt U p a) :
    M.presheaf.germ U.val (affinePoint U p) (pointOf_mem U p) a ≠ 0 := by
  intro he
  have hzero : M.presheaf.germ U.val (affinePoint U p) (pointOf_mem U p) a =
      M.presheaf.germ U.val (affinePoint U p) (pointOf_mem U p) 0 :=
    he.trans (map_zero _).symm
  obtain ⟨V,hv,i,j,hij⟩ := M.presheaf.germ_eq _ _ _ a 0 hzero
  obtain ⟨r,hv',hr⟩ := U.2.exists_basicOpen_le (V := V) ⟨_,hv⟩ (pointOf_mem U p)
  let l := homOfLE (show X.basicOpen r ≤ V from hv')
  have e : M.presheaf.map (homOfLE (X.basicOpen_le r)).op a =
      M.presheaf.map (homOfLE (X.basicOpen_le r)).op 0 := by
    rw [Subsingleton.elim i j] at hij
    rw [Subsingleton.elim (homOfLE (X.basicOpen_le r)) (l ≫ j),
      op_comp, Functor.map_comp]
    exact congrArg (M.presheaf.map l.op) hij
  obtain ⟨n,hn⟩ := ((hm U).2 r).2 _ _ e
  rw [smul_zero] at hn
  exact (pointOf_basic U p r).mp hr (p.isPrime.mem_of_pow_mem n ((ha _).mp hn))

theorem CyclicAt.in_support (hm : Coherent M) {p : PrimeSpectrum Γ(X,U)} {a : Γ(M,U)}
    (ha : CyclicAt U p a) : affinePoint U p ∈ supp M :=
  ⟨⟨_,_,ha.germ_ne_zero U hm⟩⟩

end IsoSupport
