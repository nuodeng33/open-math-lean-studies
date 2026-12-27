module
public import SecondPoleLinkPeakDirectionRequirements
public import FirstResidueDirections
public import CF220.Final
public import CF235.Final
public import CF272.Final

/-! Read 64-bit and 80-bit source words into the same lists of monomials. Prove the three direct tests with their original ideals. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
open MultiplicationBudget.BReflection
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000

theorem wide_key {K : Type} [CommRing K] (x : ℕ → K) : ∀ n i k,
    TransferWide.evalMKey x n i k=evalMKey x n i k
  | 0,_,_ => rfl
  | n+1,i,k => by rw [TransferWide.evalMKey,evalMKey,wide_key x n]

theorem wide_poly {K : Type} [CommRing K] (x : ℕ → K) (n : ℕ) : ∀ p,
    TransferWide.evalSPoly n x p=evalSPoly n x p
  | [] => rfl
  | (m,c)::p => by rw [TransferWide.evalSPoly,evalSPoly,wide_key,wide_poly x n p]

theorem from_wide {n : ℕ} {before after : List ℕ}
    (e : before.map (TransferWide.unpackSPoly 2502)=after.map (unpackSPoly 2502))
    (h : (1 : MvPolynomial (Fin n) (ZMod 31)) ∈
      Ideal.span (TransferWide.Reduction.generators 31 n 2502 before)) :
    excludes n 2502 after := by
  intro K _ _ x ha
  apply TransferWide.Reduction.unit_exclusion x _ h
  intro u hu
  rw [wide_poly]
  have q : TransferWide.unpackSPoly 2502 u ∈ before.map (TransferWide.unpackSPoly 2502) :=
    List.mem_map_of_mem hu
  rw [e] at q
  obtain ⟨v,hv,hEq⟩ := List.mem_map.mp q
  rw [←hEq]
  exact ha v hv

#print axioms wide_key
#print axioms wide_poly
#print axioms from_wide

theorem true220 : Need220 := by
  exact from_unit System220.sys220_reflection_tenth_complete_te0010w_unit_ideal

#print axioms true220

theorem true235 : Need235 := by
  exact from_unit System235.sys235_reflection_tenth_complete_te0300b_d_unit_ideal

#print axioms true235

theorem true272 : Need272 := by
  exact from_unit System272.sys272_reflection_tenth_complete_te1000w_b_unit_ideal

#print axioms true272

end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
