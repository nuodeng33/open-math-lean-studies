module

public import LogRank.SliceVisible

/-! The exponential moment of the number of excluded positions is small at every fixed endpoint. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {H : B → Fin s → Finset (Fin q)} {T : I → B → B}
  {S : Finset I} {e : Query s q Y → B} {t : B → B}

abbrev Choice (s q : ℕ) := Fin s → Fin q

def chargeAt (D : Finset (Fin q)) (x : Fin q) : ℕ := if x ∈ D then 1 else 0

def lostCount (H : B → Fin s → Finset (Fin q)) (w : Choice s q) (z : B) :=
  ∑ j, chargeAt (H z j) (w j)

def weight (H : B → Fin s → Finset (Fin q)) (w : Choice s q) (z : B) :=
  (2:ℕ)^(16*lostCount H w z)

theorem one_position {D : Finset (Fin q)} (hd : 65536*D.card ≤ q) :
    ∑ x, (65536:ℕ)^chargeAt D x ≤ 2*q := by
  have hh (x : Fin q) :
      (65536:ℕ)^chargeAt D x ≤ 1+65536*(if x ∈ D then 1 else 0) := by
    by_cases h : x ∈ D <;> norm_num [chargeAt,h]
  apply (sum_le_sum (s := univ) fun x _ => hh x).trans
  rw [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    show univ.filter (fun x => x ∈ D) = D by ext;simp]
  omega

theorem moment (hh : ∀ z j, 65536*(H z j).card ≤ q) (z : B) :
    ∑ w, weight H w z ≤ 2^s * Fintype.card (Choice s q) := by
  let f (j : Fin s) (i : Fin q) := (65536:ℕ)^chargeAt (H z j) i
  have he (w) : weight H w z = ∏ j, f j (w j) := by
    rw [weight,pow_mul]
    simp only [f,lostCount,prod_pow_eq_pow_sum]
    rfl
  simp only [he,← Fintype.prod_sum f,Choice,Fintype.card_fun,Fintype.card_fin,← mul_pow]
  exact (Finset.prod_le_prod (s := univ) (fun j _ => one_position (hh z j))).trans_eq
    (by rw [prod_const,card_univ,Fintype.card_fin])

end LogRank.Slice
