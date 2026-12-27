import FirstPoleTiedLayer
import FirstPoleTiedSubring

/-! All four principal directions and all four pole choices use the same reduction map. A pole is registered by a unit numerator and a small denominator. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000


open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def Bounded (V : Valuation K Γ) (z : Fin 11 → K) :=
  ∀ i : Fin 11, i≠7 → i≠8 → V (z i)≤1

def picture (V : Valuation K Γ) (z : Fin 11 → K) :=
  ground V ∘ clearVec (poleDiv V (z 7)) (poleDiv V (z 8)) z

theorem picture_at {V : Valuation K Γ} (z : Fin 11 → K) (i : Fin 11)
    (a : i≠7) (b : i≠8) : picture V z i=ground V (z i) := by
  fin_cases i <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim

theorem picture_u {V : Valuation K Γ} (z : Fin 11 → K) :
    picture V z 7=if hasPole V (z 7) then 1 else ground V (z 7) := by
  change ground V (poleDiv V (z 7)*z 7)=_
  rw [pole_pivot]
  cases hasPole V (z 7) <;> simp [ground_one]

theorem picture_c {V : Valuation K Γ} (z : Fin 11 → K) :
    picture V z 8=if hasPole V (z 8) then 1 else ground V (z 8) := by
  change ground V (poleDiv V (z 8)*z 8)=_
  rw [pole_pivot]
  cases hasPole V (z 8) <;> simp [ground_one]

theorem reduce_zero (V : Valuation K Γ) (R S U C : K) (z : Fin 11 → K)
    (hR : V R≤1) (hS : V S≤1) (hU : V U≤1) (hC : V C≤1)
    (hz : ∀ i,V (z i)≤1) (j : Fin 11) (h : clearedRow R S U C z j=0) :
    clearedRow (ground V R) (ground V S) (ground V U) (ground V C) (ground V ∘ z) j=0 := by
  let A := V.valuationSubring
  let t : Fin 11 → A := fun i => ⟨z i,hz i⟩
  let a : A := ⟨R,hR⟩
  let b : A := ⟨S,hS⟩
  let u : A := ⟨U,hU⟩
  let c : A := ⟨C,hC⟩
  have e : clearedRow a b u c t j=0 := by
    apply A.subtype_injective
    rw [clearedRow_map,map_zero]
    exact h
  have l : ground V ∘ z=residue A ∘ t := funext fun i => ground_lift V (t i)
  rw [l,show ground V R=residue A a from ground_lift V a,
    show ground V S=residue A b from ground_lift V b,
    show ground V U=residue A u from ground_lift V u,
    show ground V C=residue A c from ground_lift V c,
    ←clearedRow_map,e,map_zero]

theorem principal (V : Valuation K Γ) (R S : K) (z : Fin 11 → K) (h s : Bool)
    (hR : V R≤1) (hS : V S≤1) (hr : ground V R=bit h) (hs : ground V S=bit s)
    (b : Bounded V z) (eq : ∀ j,liftRow R S z j=0) :
    ∀ j,evalTerms (face ⟨h,s,hasPole V (z 7),hasPole V (z 8)⟩ j) (picture V z)=0 := by
  let U := poleDiv V (z 7)
  let C := poleDiv V (z 8)
  obtain ⟨hu,uu,ur⟩ := pole_bounds V (z 7)
  obtain ⟨hc,cc,cr⟩ := pole_bounds V (z 8)
  have full (i : Fin 11) : V (clearVec U C z i)≤1 := by
    fin_cases i
    · exact b 0 (by decide) (by decide)
    · exact b 1 (by decide) (by decide)
    · exact b 2 (by decide) (by decide)
    · exact b 3 (by decide) (by decide)
    · exact b 4 (by decide) (by decide)
    · exact b 5 (by decide) (by decide)
    · exact b 6 (by decide) (by decide)
    · exact uu
    · exact cc
    · exact b 9 (by decide) (by decide)
    · exact b 10 (by decide) (by decide)
  intro j
  have x := reduce_zero V R S U C _ hR hS hu hc full j
    (by rw [clear_eq,eq j,mul_zero])
  unfold U C at x
  rw [hr,hs,ur,cr] at x
  rw [face_eq]
  exact x

#print axioms picture_at
#print axioms picture_u
#print axioms picture_c
#print axioms reduce_zero
#print axioms principal
end
end MultiplicationBudget.BReflection.Balanced
