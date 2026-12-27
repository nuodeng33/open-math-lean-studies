import FirstPoleTiedFrame
import FirstPoleTiedCentralMap

/-! Retain the two triangular equations and the three two-by-two minors in the residue field. The slopes vanish because the constant is unbounded. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {w : Fin 11 → K} {R S : K}

theorem pole_value (a b : V.valuationSubring) (c : K) (hc : 1<V c)
    (e : (a:K)+c*(b:K)=0) : residue V.valuationSubring b=0 := by
  apply (residue_eq_zero_iff b).mpr
  apply (Valuation.mem_maximalIdeal_iff K V).mpr
  have h : c*(b:K) = -(a:K) := eq_neg_of_add_eq_zero_right e
  by_contra hlarge
  have k : 1≤V (b:K) := le_of_not_gt hlarge
  have l : 1<V (c*(b:K)) := by
    rw [map_mul]
    exact hc.trans_le (le_mul_of_one_le_right zero_le k)
  rw [h,Valuation.map_neg] at l
  exact l.not_ge (show V (a:K)≤1 from a.property)

theorem state_reduced (z : State V.valuationSubring) (flag : Bool)
    (sel : if flag then z.w 0=1 else z.H=1)
    (c : K) (hc : 1<V c)
    (eq : ∀ j,(z.map V.valuationSubring.subtype).row c j) :
    let t := z.map (residue V.valuationSubring)
    Relations t (t.numer flag) ∧ ∀ j,t.ev (slope j)=0 := by
  let A := V.valuationSubring
  have choice : if flag then (z.map A.subtype).w 0=1 else (z.map A.subtype).H=1 := by
    cases flag
    · change z.H=1 at sel
      change A.subtype z.H=1
      rw [sel,map_one]
    · change z.w 0=1 at sel
      change A.subtype (z.w 0)=1
      rw [sel,map_one]
  have h : Relations z (z.numer flag) := by
    apply Relations.pull A.subtype A.subtype_injective
    rw [State.numer_map]
    exact (z.map A.subtype).relations flag choice c eq
  constructor
  · have f := h.map (residue A)
    rw [State.numer_map] at f
    exact f
  intro j
  have hz := eq j
  change (z.map A.subtype).row c j at hz
  rw [State.row,←State.ev_map,←State.ev_map] at hz
  exact (State.ev_map z (residue A) _).symm.trans
    (pole_value (V:=V) (z.ev (intercept j)) (z.ev (slope j)) c hc hz)

def center (V : Valuation K Γ) (R S : K) (w : Fin 11 → K) : State (ResidueField V.valuationSubring) :=
  ⟨ground V R,ground V S,picture V w⟩

theorem reduce_all (p : Frame V R S w) (hu : V (w 7)≤1) (hc : 1<V (w 8)) (flag : Bool)
    (sel : if flag then w 0=1 else R=1) :
    let t := center V R S w
    Relations t (t.numer flag) ∧ ∀ j,t.ev (slope j)=0 := by
  let A := V.valuationSubring
  let z : State A := ⟨⟨R,p.r⟩,⟨S,p.t⟩,fun i => ⟨affinePoint w i,p.integral hu hc i⟩⟩
  have pick : if flag then z.w 0=1 else z.H=1 := by
    cases flag
    · exact A.subtype_injective (show R=1 from sel)
    · exact A.subtype_injective (show w 0=1 from sel)
  have ha : ∀ j,(z.map A.subtype).row (w 8) j :=
    (z.map A.subtype).equations p.b
      (c_unit ((map_ne_zero V).mp (zero_lt_one.trans hc).ne')) (w 8) (p.affine hc)
  have t : center V R S w=z.map (residue A) := by
    have hR : ground V R=residue A z.H := ground_lift V z.H
    have hS : ground V S=residue A z.S := ground_lift V z.S
    have e : picture V w=residue A ∘ z.w := by
      rw [picture_finite hu hc]
      exact funext fun i => ground_lift V (z.w i)
    rw [center,hR,hS,e]; rfl
  rw [t]
  exact state_reduced z flag pick (w 8) hc ha

#print axioms pole_value
#print axioms state_reduced
#print axioms reduce_all
end
end MultiplicationBudget.BReflection.Balanced.Compensated
