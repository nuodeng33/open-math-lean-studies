module

public import LogRank.CommonGenerators

/-!
On the symmetric tables of the restricted problem, a short fixed
list of multipliers suffices. Its pair products can be required
to be linearly independent. The input rank is the original rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Dilute
variable {X Y : Type} [Fintype X] [Fintype Y] {V : Space X} {a b k : ℕ}

theorem normalized_bound (h : Bound V a (dim V)) (hV : 0 < dim V) (hvv : V ≤ V*V) :
    a ≤ dim V := by
  have hx := h.raw 0 1
  simp only [Nat.zero_add,pow_two,pow_one,mul_one] at hx
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left a (ProductGrowth.mono hvv)).trans hx) hV

theorem small_list (h : Bound V a (dim V)) (ha : 0 < a) (hV : 0 < dim V)
    (hvv : V ≤ V*V) :
    ∃ C ≤ V, Generates C V ∧
      2*dim (C*C) = dim C * dim C + dim C ∧
      a * dim C ≤ 4 * height (dim V) * dim V := by
  let K := dim V / a + 1
  have hk : dim V ≤ K * a := (Nat.lt_mul_div_succ _ ha).le.trans_eq (Nat.mul_comm _ _)
  have hc : K*a ≤ 2*dim V := by
    have hh := Nat.div_mul_le_self (dim V) a
    have he := normalized_bound h hV hvv
    unfold K
    rw [Nat.add_mul]
    omega
  obtain ⟨U,hu,hg,hs⟩ := common_of_bound h ha (Nat.succ_pos (dim V/a)) hk
  change dim U ≤ K*(2*height (dim V)) at hs
  obtain ⟨C,hC,he,hm,hp,_⟩ := common V
  refine ⟨C,hC,he,hp,?_⟩
  apply (Nat.mul_le_mul_left _ ((hm U hu hg).trans hs)).trans
  calc
    _ = (K*a)*(2*height (dim V)) := by ring
    _ ≤ 2*dim V * (2*height (dim V)) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

def ListTest (t : ℕ) : Prop :=
  ∃ A p : ℕ, ∀ (I : Type) [Fintype I] [Nonempty I] (g : I → I → Bool),
    let s := (bitMatrix g).rank
    let V := columns g
    3 ≤ s → Function.swap g = g →
    (∃ k : ℕ, height s ^ t ≤ k ^ (t+1) ∧ ∃ C ≤ V, C*V = V*V ∧
      2*dim (C*C) = dim C * dim C + dim C ∧ 2^k * dim C ≤ 4*height s*s) →
      ∃ F : Finset I, Fintype.card I ≤ 2^(A*height s^p)*F.card ∧ Thin g ((s+1)/2) F

theorem claim_iff_list (t : ℕ) : Claim ↔ ListTest t := by
  constructor
  · intro h
    obtain ⟨A,p,he⟩ := claim_iff_real_menu.mp h
    refine ⟨A,p,fun I _ _ g _ hs _ => ?_⟩
    have hl := (realMenuMin_zero_iff g _ (Nat.two_pow_pos _)).mp (he I I g)
    rw [StripLibrary,hs,or_self] at hl
    obtain ⟨U,hu,hb⟩ := hl.big Finset.univ_nonempty
    rw [Finset.card_univ] at hb
    exact ⟨U,hb,hu⟩
  rintro ⟨A,p,h⟩
  apply (claim_iff_test t).mpr
  refine ⟨A,p,fun I _ _ g hr hs hh => ?_⟩
  obtain ⟨k,hk,hu⟩ := hh
  have hx := hu.direct
  rw [← dim_columns g] at hx
  obtain ⟨C,hc,he,hp,hb⟩ := small_list hx (Nat.two_pow_pos _)
    (by rw [dim_columns]; omega) (columns_square g)
  rw [dim_columns] at hb
  exact h I g hr hs ⟨k,hk,C,hc,he,hp,hb⟩

end LogRank.Paired
