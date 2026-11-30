import MatrixCertificates.Degree32BLinear
import MatrixCertificates.MultiplicationChartDiscard

/-! The coefficient of degree six in the normalized B octic distinguishes
effective prefixes, independently of the choice of raw factors. -/
namespace MultiplicationBudget.BBranchCoordinate

open Polynomial Degree32BLinear
noncomputable section

open private MultiplicationBudget.Degree32BLinear.q4
  MultiplicationBudget.Degree32BLinear.q8
  MultiplicationBudget.Degree32BLinear.wire_heads from MatrixCertificates.Degree32BLinear

def rawSix (z : Fin 35 → ℝ) : ℝ :=
  (z 0 + z 1)^2 + 2 * z 0 * z 1 + z 3 + z 5

private def operand (g u v : ℝ) : ℝ[X] :=
  X^4 + C g * X^3 + C u * X^2 + C v * X

private theorem operand_six (g u v s t : ℝ) :
    (operand g u v * operand g s t).coeff 6 = g^2 + u + s := by
  have he : operand g u v * operand g s t =
      X^8 + C (g+g)*X^7 + C (g^2+u+s)*X^6 + C (v+t+g*(u+s))*X^5 +
      C (u*s+g*(v+t))*X^4 + C (u*t+s*v)*X^3 + C (v*t)*X^2 := by
    simp only [operand,map_add,map_mul,map_pow]; ring
  rw [he]
  simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
  norm_num

theorem wireC_coeff_six (z : Fin 35 → ℝ) :
    (wireC z).coeff 6 = rawSix z := by
  let g := z 0 + z 1
  let m := z 0 * z 1
  have h4 : MultiplicationBudget.Degree32BLinear.q4 z = X^4 + C g * X^3 + C m * X^2 := by
    simp only [MultiplicationBudget.Degree32BLinear.q4,g,m,map_add,map_mul]; ring
  have h8 : MultiplicationBudget.Degree32BLinear.q8 z = operand g (m+z 3) (z 2) * operand g (m+z 5) (z 4) := by
    unfold MultiplicationBudget.Degree32BLinear.q8
    rw [h4]
    simp only [operand,map_add]; ring
  unfold wireC
  simp only [coeff_add,h8,operand_six,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,h4]
  simp only [show (X*X:ℝ[X])=X^2 by ring,coeff_X_pow]
  norm_num
  dsimp only [rawSix,g,m]
  ring

/-- The first of the 17 effective prefix coordinates is exactly the raw
formula; the same witness has the original two registers and 14 readouts. -/
theorem effective_of_raw (p : ℝ[X]) (z : Fin 35 → ℝ)
    (out : p = Rank32.wire .product20 (fun j => C (z j)) X)
    (monic : p.coeff 32 = 1) (centered : p.coeff 31 = 0) :
    ∃ (x : BPoint) (weights : List ℝ), x.u = rawSix z ∧
      x.c = wireC z ∧ x.d = wireD z ∧ weights.length = 14 ∧
      p = x.c*x.d^2 + Normal.linearPart (bBasis x.c x.d) weights := by
  subst p
  have ⟨lead,sublead⟩ := MultiplicationBudget.Degree32BLinear.wire_heads z
  have one := lead.symm.trans monic
  rw [one,one_mul,centered] at sublead
  obtain ⟨u,v,w,s,t,b0,b1,b2,b4,d8,d6,d5,d4,d3,d2,d1,d0,hC,hD⟩ :=
    wire_prefix_coordinates z (by linarith only [sublead])
  obtain ⟨weights,len,hout⟩ := product20_centered z monic centered
  have hu : (wireC z).coeff 6 = u := by
    rw [hC]
    simp only [oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
    norm_num
  let x : BPoint := ⟨u,v,w,s,t,b0,b1,b2,b4,d8,d6,d5,d4,d3,d2,d1,d0⟩
  have xc : x.c = wireC z := hC.symm
  have xd : x.d = wireD z := hD.symm
  refine ⟨x,weights,hu.symm.trans (wireC_coeff_six z),xc,xd,len,?_⟩
  rw [xc,xd]
  exact hout

/-- Distinct octic coordinates in an indexed family with a common output
give an injectively indexed family of effective representations of that output. -/
theorem injective_effective_branches {ι : Type*} (p : ℝ[X]) (z : ι → Fin 35 → ℝ)
    (out : ∀ i, p = Rank32.wire .product20 (fun j => C (z i j)) X)
    (monic : p.coeff 32 = 1) (centered : p.coeff 31 = 0)
    (separated : Function.Injective (fun i => rawSix (z i))) :
    ∃ x : ι → BPoint, Function.Injective x ∧ ∀ i, (x i).u = rawSix (z i) ∧
      ∃ weights : List ℝ, weights.length = 14 ∧
      p = (x i).c*(x i).d^2 + Normal.linearPart (bBasis (x i).c (x i).d) weights := by
  choose x weights hx _ _ hw hrep using fun i => effective_of_raw p (z i) (out i) monic centered
  refine ⟨x, ?_, fun i => ⟨hx i, weights i, hw i, hrep i⟩⟩
  intro i j e
  exact separated ((hx i).symm.trans ((congrArg BPoint.u e).trans (hx j)))

/-- A nonzero polynomial relation with polynomial parameter coefficients
must have degree at least the number of distinct roots present throughout
a nonempty open set of parameters. -/
theorem degree_of_open_branches {n k : ℕ} (Q : (MvPolynomial (Fin n) ℝ)[X])
    (nonzero : Q ≠ 0) {U : Set (Fin n → ℝ)} (opened : IsOpen U) (inhabited : U.Nonempty)
    (branches : ∀ v ∈ U, ∃ r : Fin k → ℝ, Function.Injective r ∧
      ∀ j, (Q.map (MvPolynomial.eval v)).IsRoot (r j)) : k ≤ Q.natDegree := by
  classical
  have h : ∃ v ∈ U, MvPolynomial.eval v Q.leadingCoeff ≠ 0 := by
    by_contra! vanish
    exact (leadingCoeff_ne_zero.mpr nonzero) (Dimension.zero_of_vanish_on_open _ opened inhabited vanish)
  obtain ⟨v,hv,lc⟩ := h
  obtain ⟨r,inj,root⟩ := branches v hv
  let f := MvPolynomial.eval v
  have hq : Q.map f ≠ 0 := leadingCoeff_ne_zero.mp (by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero f lc]; exact lc)
  let points := Finset.univ.map (⟨r,inj⟩ : Fin k ↪ ℝ)
  have sub : points.val ⊆ (Q.map f).roots := by
    intro y hy
    have mem : y ∈ points := hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp mem
    exact (mem_roots hq).2 (root j)
  have bound := card_le_degree_of_subset_roots sub
  simpa only [points, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    natDegree_map_of_leadingCoeff_ne_zero f lc] using bound

#print axioms degree_of_open_branches
#print axioms wireC_coeff_six
#print axioms effective_of_raw
#print axioms injective_effective_branches

end
end MultiplicationBudget.BBranchCoordinate
