module

public import LogRank.FibreProjection

/-! The number of coordinates failing the projection condition is bounded by the bit-length of the coloring. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable (C : (Fin q → X) → J)

theorem blocked_rate [Nonempty X] [Fintype J] :
    2^(blocked C).card ≤ Fintype.card J := by
  choose A ha he using witness C
  let p := C ∘ entries A
  have hn : Nonempty (ProductSet A) := ⟨fun i => ⟨(ha i).choose,(ha i).choose_spec⟩⟩
  have hp : 0 < Fintype.card (ProductSet A) := Fintype.card_pos
  have hh (j : J) : 2^(blocked C).card * (univ.filter fun u => p u = j).card ≤
      Fintype.card (ProductSet A) := by
    apply (Nat.mul_le_mul_left _ (projected_count C A j)).trans
    rw [← product_factor,← prod_mul_distrib]
    apply (Finset.prod_le_prod (s := univ) (fun i _ => he i j)).trans_eq
    simp [ProductSet,Fintype.card_pi]
  apply Nat.le_of_mul_le_mul_right _ hp
  have hu := sum_le_sum (s := univ) (fun j _ => hh j)
  rw [← mul_sum,← card_eq_sum_card_fiberwise (f := p) (fun _ _ => mem_univ _),
      sum_const,smul_eq_mul,card_univ,card_univ] at hu
  exact hu

theorem blocked_size [Nonempty X] [Fintype J] (hc : Fintype.card J ≤ 2^a) :
    (blocked C).card ≤ a :=
  (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp ((blocked_rate C).trans hc)

theorem extract_color {i : Fin q} (hi : Good C i) :
    Extracts (fun S => ∃ c, ∀ x ∈ S, Projects C i c x) 2 := by
  intro A
  obtain ⟨c,hc⟩ := hi A
  exact ⟨_,filter_subset _ _,hc,c,fun _ hx => (mem_filter.mp hx).2⟩

theorem is_good {i : Fin q} (hi : i ∉ blocked C) : Good C i :=
  of_not_not (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))

end LogRank.Fibre
