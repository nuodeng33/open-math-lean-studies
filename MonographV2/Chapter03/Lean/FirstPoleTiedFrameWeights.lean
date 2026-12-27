import FirstPoleTiedExtend
import FirstPoleTiedWeights
import FirstPoleTiedWTerms

/-! Pass to a weighted leading solution while preserving the prescribed constant coordinates. The ordered choice of a scale gives all earlier zeros. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem ground_over {L Δ : Type} [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Δ]
    (V : Valuation K Γ) (W : Valuation L Δ) [V.HasExtension W] {x : K} (hx : V x≤1) :
    ground W (algebraMap K L x) =
      algebraMap (ResidueField V.valuationSubring) (ResidueField W.valuationSubring) (ground V x) := by
  let a : V.valuationSubring := ⟨x,hx⟩
  rw [show ground V x=residue V.valuationSubring a from ground_lift V a]
  exact ground_lift W (algebraMap V.valuationSubring W.valuationSubring a)

variable {n m : ℕ}

structure Reduced (w : Fin 11 → ℕ) (p : Fin m → List Term) (levels : Fin m → ℕ)
    (ids : Fin n → Fin 11) (constants : Fin 11 → ℕ) (k : Fin n) (y : Fin 11 → K) : Prop where
  chosen : y (ids k)=1
  before : ∀ i,i<k → y (ids i)=0
  fixed : ∀ i,w i=0 → y i=(constants i:K)
  eq : ∀ i,evalTerms (lowest w (levels i) (p i)) y=0

theorem inspect (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (w : Fin 11 → ℕ) (p : Fin m → List Term) (levels : Fin m → ℕ)
    (ids : Fin n → Fin 11) (constants : Fin 11 → ℕ)
    (positive : ∀ i,0<w (ids i)) (cover : ∀ i,0<w i → ∃ j,ids j=i)
    (bound : ∀ i,atLeast w (levels i) (p i)=true)
    (x : Fin 11 → K)
    (small : ∀ i,V (x (ids i))<1) (hn : ∃ i,x (ids i)≠0)
    (fixed : ∀ i,w i=0 → V (x i)≤1 ∧ ground V (x i)=(constants i:ResidueField V.valuationSubring))
    (eq : ∀ i,evalTerms (p i) x=0)
    (exc : ∀ {F : Type} [Field F] [CharP F 31] (k : Fin n) (y : Fin 11 → F),
        Reduced w p levels ids constants k y → False) : False := by
  let L := AlgebraicClosure K
  obtain ⟨A,hA⟩ := overfield V L
  let W := A.valuation
  let : V.HasExtension W := hA
  let : CharP (ResidueField W.valuationSubring) 31 := preserve31 V W
  let φ := algebraMap K L
  have h (i : Fin n) : W ((φ ∘ x) (ids i))<1 :=
    (Valuation.HasExtension.val_map_lt_one_iff V W _).mpr (small i)
  have b (i : Fin 11) (hi : w i=0) : W ((φ ∘ x) i)≤1 :=
    (Valuation.HasExtension.val_map_le_one_iff V W _).mpr (fixed i hi).1
  obtain ⟨i,hi⟩ := hn
  obtain ⟨k,ρ,s⟩ := select_scale W w (φ ∘ x) ids positive cover h b
    ⟨i,(map_ne_zero φ).mpr hi⟩
  refine exc k s.face ⟨s.at_one,s.before,?_,?_⟩
  · intro j hj
    rw [s.fixed j hj]
    change ground W (algebraMap K L (x j))=_
    rw [ground_over V W (fixed j hj).1,(fixed j hj).2,map_natCast]
  intro j
  exact one W w (levels j) ρ s.nonzero s.small s.coord (φ ∘ x) s.unscale
    (p j) (bound j) (by rw [←evalTerms_map,eq j,map_zero])

#print axioms ground_over
#print axioms inspect
end
end MultiplicationBudget.BReflection.Balanced.Blowup
