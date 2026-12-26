import Ch4.SixRows
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis

/-! The quotient by V inside the actual product subspace. The basis
vectors are listed as polynomials, in the printed order of Lemma 4.2. -/
namespace MultiplicationBudget.SixRows
open ABCCommon Polynomial
noncomputable section

variable (p : Base)

def restrictedV : Submodule ℝ (products p) := (V p).comap (products p).subtype

abbrev ProductQuotient := (products p) ⧸ restrictedV p

def writeSix : (Fin 6 → ℝ) →ₗ[ℝ] (products p) :=
  (lin p).codRestrict (products p) (row_mem p)

def quotientMap : (Fin 6 → ℝ) →ₗ[ℝ] ProductQuotient p :=
  (restrictedV p).mkQ.comp (writeSix p)

theorem quotientMap_bijective : Function.Bijective (quotientMap p) := by
  constructor
  · intro x y h
    have hxy : basisRows p x - basisRows p y ∈ V p :=
      (Submodule.Quotient.eq (restrictedV p) (x:=writeSix p x) (y:=writeSix p y)).mp h
    have hxx : basisRows p x - basisRows p x ∈ V p := by simp
    exact congrArg Prod.snd ((read_mod p hxx).symm.trans (read_mod p hxy))
  intro u
  obtain ⟨Y,rfl⟩ := (restrictedV p).mkQ_surjective u
  obtain ⟨v,hv,_⟩ := (six_coordinates p Y.val).mp Y.property
  refine ⟨v,Eq.symm ?_⟩
  exact (Submodule.Quotient.eq (restrictedV p) (x:=Y) (y:=writeSix p v)).mpr hv

def coordinates : (Fin 6 → ℝ) ≃ₗ[ℝ] ProductQuotient p :=
  LinearEquiv.ofBijective (quotientMap p) (quotientMap_bijective p)

def quotientBasis : Module.Basis (Fin 6) ℝ (ProductQuotient p) :=
  (Pi.basisFun ℝ (Fin 6)).map (coordinates p)

def displayed : Fin 6 → ℝ[X] := ![H p^2,H p*X^2,H p*X,L p*X^2,L p*X,X^3]

theorem basis_representatives (i : Fin 6) :
    (writeSix p (Pi.basisFun ℝ (Fin 6) i)).val = displayed p i := by
  change basisRows p (Pi.basisFun ℝ (Fin 6) i) = _
  rw [Pi.basisFun_apply]
  fin_cases i <;> norm_num [basisRows,displayed,Pi.single_apply]

theorem basis_classes (i : Fin 6) :
    ∃ H : displayed p i ∈ products p, quotientBasis p i =
      (restrictedV p).mkQ ⟨displayed p i,H⟩ := by
  let v := writeSix p (Pi.basisFun ℝ (Fin 6) i)
  have he : v.val = displayed p i := basis_representatives p i
  have hm : displayed p i ∈ products p := he ▸ v.property
  exact ⟨hm,congrArg (restrictedV p).mkQ (show v = ⟨displayed p i,hm⟩ from Subtype.ext he)⟩

theorem quotient_finrank : Module.finrank ℝ (ProductQuotient p) = 6 := by
  rw [Module.finrank_eq_card_basis (quotientBasis p),Fintype.card_fin]

theorem square_coordinates (x : Fin 4 → ℝ) :
    ∃ h : operand p x ^ 2 ∈ products p,
      (restrictedV p).mkQ ⟨operand p x ^ 2,h⟩ = coordinates p (q p x) := by
  have hm : operand p x ^ 2 ∈ products p := by
    rw [sq]
    exact product_mem p (operand_mem p x) (operand_mem p x)
  exact ⟨hm,(Submodule.Quotient.eq (restrictedV p) (x:=⟨operand p x ^ 2,hm⟩)
    (y:=writeSix p (q p x))).mpr (square_mem p x)⟩

#print axioms restrictedV
#print axioms ProductQuotient
#print axioms writeSix
#print axioms quotientMap
#print axioms quotientMap_bijective
#print axioms coordinates
#print axioms quotientBasis
#print axioms displayed
#print axioms basis_representatives
#print axioms basis_classes
#print axioms quotient_finrank
#print axioms square_coordinates
end
end MultiplicationBudget.SixRows
