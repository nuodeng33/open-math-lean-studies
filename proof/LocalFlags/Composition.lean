module

public import LocalFlags.Budgets

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open IsLocalRing

variable {K : Type} [Field K] {B : ValuationSubring K}
  {C : ValuationSubring (ResidueField B)} {x : K}

lemma red_inverse (hx : x ∈ B) (hi : x⁻¹ ∈ B) (ne : x ≠ 0) :
    red B x⁻¹ hi = (red B x hx)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  exact (red_product B.one_mem hi hx (inv_mul_cancel₀ ne).symm).symm.trans (red_one B)

def compose (B : ValuationSubring K) (C : ValuationSubring (ResidueField B)) :
    ValuationSubring K where
  carrier := {x | ∃ hx : x ∈ B, red B x hx ∈ C}
  zero_mem' := ⟨B.zero_mem,by rw [(red_zero _).mpr B.nonunits.zero_mem];exact C.zero_mem⟩
  one_mem' := ⟨B.one_mem,by rw [red_one];exact C.one_mem⟩
  add_mem' := by
    rintro x y ⟨hx,ax⟩ ⟨hy,ay⟩
    exact ⟨B.toSubring.add_mem hx hy,by rw [red_add hx hy];exact C.toSubring.add_mem ax ay⟩
  mul_mem' := by
    rintro x y ⟨hx,ax⟩ ⟨hy,ay⟩
    exact ⟨B.toSubring.mul_mem hx hy,by rw [red_mul hx hy];exact C.toSubring.mul_mem ax ay⟩
  neg_mem' := by
    rintro x ⟨hx,ax⟩
    refine ⟨B.toSubring.neg_mem hx,?_⟩
    have e : red B (-x) (B.toSubring.neg_mem hx) = -red B x hx := map_neg (residue B) ⟨x,hx⟩
    rw [e]
    exact C.toSubring.neg_mem ax
  mem_or_inv_mem' := by
    intro x
    by_cases bad : x ∈ B.nonunits
    · exact Or.inl ⟨ValuationSubring.nonunits_subset bad,by
        rw [(red_zero _).mpr bad];exact C.zero_mem⟩
    obtain ⟨ne,inv⟩ := unscale bad
    by_cases inside : x ∈ B
    · rcases C.mem_or_inv_mem (red B x inside) with yes|yes
      · exact Or.inl ⟨inside,yes⟩
      exact Or.inr ⟨inv,by rw [red_inverse inside inv ne];exact yes⟩
    exact Or.inr ⟨inv,by rw [(red_zero _).mpr
      (B.inv_mem_nonunits_iff.mpr (Or.inr inside))];exact C.zero_mem⟩

lemma compose_small (hx : x ∈ B) (bad : red B x hx ∈ C.nonunits) :
    x ∈ (compose B C).nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  refine or_iff_not_imp_left.mpr ?_
  rintro ne ⟨hi,good⟩
  have wrong := small_mul good bad
  rw [←red_product B.one_mem hi hx (inv_mul_cancel₀ ne).symm,red_one] at wrong
  exact unit_survives C wrong

variable [CharZero K] [CharZero (ResidueField B)] {O : ValuationSubring K} {S : Directions K}

lemma above_compose (e : Above O S B) (u : Above ⊤ (relative e) C) :
    Above O S (compose B C) := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact ⟨e.base hx,u.into (red_fixed hx.1 hx.2 e) trivial⟩
  intro x hx
  apply compose_small (e.base x.property)
  rw [(red_zero _).mpr (e.vanish x hx)]
  exact C.nonunits.zero_mem

end
end MultiplicationBudget.LocalFlags
