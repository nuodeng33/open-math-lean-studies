import FirstPoleTiedSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A common weighted scale with priority among selected coordinates, leaving every zero-weight entry unchanged. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {n : ℕ} {V : Valuation K Γ}

structure AxisScale (V : Valuation K Γ) (w : Fin 11 → ℕ) (z : Fin 11 → K)
    (ids : Fin n → Fin 11) (k : Fin n) (ρ : K) : Prop where
  nonzero : ρ≠0
  small : V ρ<1
  exact_power : ρ^(w (ids k))=z (ids k)
  bound : ∀ i,V (z i/ρ^(w i))≤1
  prior : ∀ i,i<k → V (z (ids i)/ρ^(w (ids i)))<1

theorem select_scale [IsAlgClosed K] (V : Valuation K Γ) (w : Fin 11 → ℕ)
    (z : Fin 11 → K) (ids : Fin n → Fin 11)
    (pos : ∀ i,0<w (ids i)) (covers : ∀ j,0<w j → ∃ i,ids i=j)
    (small : ∀ i,V (z (ids i))<1) (fixed : ∀ j,w j=0 → V (z j)≤1)
    (hn : ∃ i,z (ids i)≠0) :
    ∃ k ρ,AxisScale V w z ids k ρ := by
  obtain ⟨k,hk,hm,he⟩ := positive_weight_max_first (w ∘ ids) pos
    (fun i => V (z (ids i))) (by
      obtain ⟨i,h⟩ := hn
      exact ⟨i,(map_ne_zero V).mpr h⟩)
  obtain ⟨ρ,hρ⟩ := IsAlgClosed.exists_pow_nat_eq (z (ids k)) (pos k)
  have nz : ρ≠0 := by
    intro bad
    rw [bad,zero_pow (pos k).ne'] at hρ
    exact hk (by rw [←hρ,map_zero])
  have positive : 0<V ρ := pos_of_ne_zero ((map_ne_zero V).mpr nz)
  have smallρ := small k
  rw [←hρ,map_pow] at smallρ
  refine ⟨k,ρ,nz,?_,hρ,?_,?_⟩
  · apply (pow_lt_pow_iff_left₀ zero_le zero_le (pos k).ne').mp
    simpa only [one_pow] using smallρ
  · intro j
    by_cases h : w j=0
    · simpa only [h,pow_zero,div_one] using fixed j h
    obtain ⟨i,rfl⟩ := covers j (Nat.pos_of_ne_zero h)
    rw [V.map_div,map_pow,div_le_one₀ (pow_pos positive _)]
    apply (pow_le_pow_iff_left₀ zero_le zero_le (pos k).ne').mp
    have t := hm i
    rw [←hρ,map_pow] at t
    simpa only [Function.comp_apply,←pow_mul,Nat.mul_comm] using t
  intro i hi
  rw [V.map_div,map_pow,div_lt_one₀ (pow_pos positive _)]
  apply (pow_lt_pow_iff_left₀ zero_le zero_le (pos k).ne').mp
  have t := he i hi
  rw [←hρ,map_pow] at t
  simpa only [Function.comp_apply,←pow_mul,Nat.mul_comm] using t

variable {w : Fin 11 → ℕ} {z : Fin 11 → K} {ids : Fin n → Fin 11} {k : Fin n} {ρ : K}

def AxisScale.coord (a : AxisScale V w z ids k ρ) (i : Fin 11) : V.valuationSubring :=
  ⟨z i/ρ^(w i),a.bound i⟩
def AxisScale.face (a : AxisScale V w z ids k ρ) := residue V.valuationSubring ∘ a.coord

theorem AxisScale.unscale (a : AxisScale V w z ids k ρ) (i : Fin 11) :
    z i=ρ^(w i)*(a.coord i:K) := (mul_div_cancel₀ _ (pow_ne_zero _ a.nonzero)).symm

theorem AxisScale.at_one (a : AxisScale V w z ids k ρ) : a.face (ids k)=1 := by
  have e : a.coord (ids k)=1 := by
    apply Subtype.ext
    change z (ids k)/ρ^(w (ids k))=1
    rw [←a.exact_power]
    exact div_self (pow_ne_zero _ a.nonzero)
  rw [AxisScale.face,Function.comp_apply,e,map_one]

theorem AxisScale.before (a : AxisScale V w z ids k ρ) (i : Fin n) (hi : i<k) :
    a.face (ids i)=0 := by
  exact (residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff K V).mpr (a.prior i hi))

theorem AxisScale.fixed (a : AxisScale V w z ids k ρ) (i : Fin 11) (e : w i=0) :
    a.face i=ground V (z i) := by
  rw [AxisScale.face,Function.comp_apply,←ground_lift]
  change ground V (z i/ρ^(w i))=_
  rw [e,pow_zero,div_one]

#print axioms select_scale
#print axioms AxisScale.unscale
#print axioms AxisScale.at_one
#print axioms AxisScale.before
#print axioms AxisScale.fixed
end
end MultiplicationBudget.BReflection.Balanced.Blowup
