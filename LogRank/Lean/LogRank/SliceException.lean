module

public import LogRank.SliceMass

/-! One word works on many columns at every nonexceptional map. The exceptional fraction has no dependence on the number of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {H : B → Fin s → Finset (Fin q)} {T : I → B → B}
  {S : Finset I} {e : Query s q Y → B} {t : B → B}

variable [Fintype B] [Fintype I] [Fintype Y]

def mass (H : B → Fin s → Finset (Fin q)) (e : Query s q Y → B) (t : B → B) :=
  ∑ y, ∑ w, weight H w (t (e (w,y)))

omit [Fintype B] in
theorem paid (hp : Poor H e t) :
    2^(2*s) * (Fintype.card Y * Fintype.card (Choice s q)) ≤ mass H e t := by
  have he := sum_le_sum (s := univ) (fun w _ => heavy hp w)
  rw [sum_const,card_univ,smul_eq_mul,sum_comm] at he
  exact le_trans (le_of_eq (by ring)) he

theorem upper (ht : Common T) (hh : ∀ z j, 65536*(H z j).card ≤ q)
    (v : B) (e : Query s q Y → B) :
    ∑ i, mass H e (T i) ≤ Fintype.card I * (2^s*(Fintype.card Y * Fintype.card (Choice s q))) := by
  have he (y : Y) :
      (∑ i, ∑ w, weight H w (T i (e (w,y)))) ≤
      Fintype.card I * (2^s*Fintype.card (Choice s q)) := by
    rw [sum_comm]
    simp_rw [common_avg ht (e (_,y)) v]
    rw [sum_comm]
    exact (sum_le_sum (fun i _ => moment hh (T i v))).trans_eq
      (by rw [sum_const,smul_eq_mul,card_univ])
  unfold mass
  rw [sum_comm]
  exact (sum_le_sum (fun y _ => he y)).trans_eq (by rw [sum_const,smul_eq_mul,card_univ];ring)

theorem exception [Nonempty Y] (ht : Common T) (hh : ∀ z j, 65536*(H z j).card ≤ q)
    (hq : 0 < q) (e : Query s q Y → B) :
    2^s * (univ.filter fun i => Poor H e (T i)).card ≤ Fintype.card I := by
  let W := Choice s q
  have hn : Nonempty W := ⟨fun _ => ⟨0,hq⟩⟩
  let v := e (Classical.choice hn,Classical.choice ‹Nonempty Y›)
  let V := univ.filter fun i => Poor H e (T i)
  have hl := sum_le_sum (s := V) (fun i hi => paid (mem_filter.mp hi).2)
  rw [sum_const,smul_eq_mul] at hl
  have hu := sum_le_sum_of_subset_of_nonneg (subset_univ V)
    (f := fun i => mass H e (T i)) (fun _ _ _ => Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^s*(Fintype.card Y*Fintype.card W))
  apply le_trans _ (hl.trans (hu.trans (upper ht hh v e)))
  change 2^s * V.card * (2^s * (Fintype.card Y * Fintype.card (Choice s q))) ≤ _
  rw [two_mul s,pow_add]
  exact le_of_eq (by ring)

end LogRank.Slice
