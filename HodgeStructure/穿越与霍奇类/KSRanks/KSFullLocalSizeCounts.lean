import KSFullLocalSizeIndices

namespace KSLocalSize
open CategoryTheory KSJet KSSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSKoszul (Box Both)
open KSRegular (simple)
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i : ℤ}

def unitBands (i : ℤ) : ℕ := if i=0 then 2 else if i=-1 ∨ i=1 then 1 else 0

def pairBands (i : ℤ) : ℕ :=
  if i=0 then 6 else if i=-1 ∨ i=1 then 4 else if i=-2 ∨ i=2 then 1 else 0

def profile (n i : ℤ) : ℕ :=
  if n=0 then (if i=0 then 16 else 0) else if n=1 then unitBands i * 4 else pairBands i

theorem low (a : Fin 4) : -1 ≤ position a := by fin_cases a <;> decide

theorem unitCount (i : ℤ) : Fintype.card (oneAt i) = unitBands i := by
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨u,v⟩ := h
    interval_cases i <;> decide
  have : IsEmpty (oneAt i) := ⟨fun x => h (x.property ▸ ⟨low x.val,KSBlade.leOne x.val⟩)⟩
  rw [Fintype.card_eq_zero,unitBands,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem pairCount (i : ℤ) : Fintype.card (twoAt i) = pairBands i := by
  by_cases h : -2 ≤ i ∧ i ≤ 2
  · obtain ⟨u,v⟩ := h
    interval_cases i <;> decide
  have : IsEmpty (twoAt i) := by
    refine ⟨fun x => h ?_⟩
    have a := low x.val.1
    have b := low x.val.2
    have c := KSBlade.leOne x.val.1
    have d := KSBlade.leOne x.val.2
    have t := x.property
    omega
  rw [Fintype.card_eq_zero,pairBands,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem outside {n : ℤ} (h : 0≤n) (e : i < -n ∨ n < i) : profile n i=0 := by
  unfold profile unitBands pairBands
  split_ifs <;> omega

end
end KSLocalSize