import FirstPoleTiedAuxDouble

/-! An auxiliary algebraic closure supplies roots of both scales. Only the characteristic of the final residue field is used. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 14900000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem side_absurd (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (w : Fin 11 → K) (x : w 5=1) (small : ∀ i,i≠5 → V (w i)<1) (active : w 7≠0)
    (eq : ∀ j,evalTerms (sideTable j) w=0) : False := by
  let L := AlgebraicClosure K
  obtain ⟨A,hA⟩ := overfield V L
  let W := A.valuation
  let : V.HasExtension W := hA
  let : CharP (ResidueField W.valuationSubring) 31 := preserve31 V W
  let φ := algebraMap K L
  refine side_closed W (φ ∘ w) ?_ ?_ ((map_ne_zero φ).mpr active) ?_
  · rw [Function.comp_apply,x,map_one]
  · intro i hi
    exact (Valuation.HasExtension.val_map_lt_one_iff V W _).mpr (small i hi)
  intro j
  rw [←evalTerms_map,eq j,map_zero]

theorem exclude_qxsb (p : Chart V true true R S z)
    (x : z 5=1) (s : z 9=1) (b : z 1=1)
    (d : V (z 2)<1) (a : V (z 0)<1) (f : V (z 3)<1) (u : 1<V (z 7))
    (g : V (z 4)<1) (t : V (z 6)<1) (c : V (z 8)<1) (r : V (z 10)<1) : False := by
  have nz : z 7≠0 := (map_ne_zero V).mp (zero_lt_one.trans u).ne'
  have v : V (z 7)⁻¹<1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u
  have eq := sideEquations _ (side_system_zero s b nz p.eq)
  refine side_absurd V (inversePoint (sidePoint R S z)) x ?_ (inv_ne_zero nz) eq
  intro i hi
  fin_cases i
  · exact a
  · exact p.r
  · exact d
  · exact f
  · exact g
  · exact (hi rfl).elim
  · exact t
  · exact v
  · exact c
  · exact p.t
  · exact r

#print axioms side_absurd
#print axioms exclude_qxsb
end
end MultiplicationBudget.BReflection.Balanced.Blowup
