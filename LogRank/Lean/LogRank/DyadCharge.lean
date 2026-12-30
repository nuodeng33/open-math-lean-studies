module

public import LogRank.DyadFamily

/-! Compare the current score against all further quotients. The term
depending on the individual observation cancels only after averaging. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup I] [AddCommGroup G] {K L c : ℝ} {F : I → A → G}

theorem lower_E {p : Law A} {g : A → ℝ} (h : ∀ a, 0 < p.val a → c ≤ g a) :
    c ≤ E p g :=
  (E_const p c).symm.trans_le (E_le h)

theorem average_bot (p : Law A) (F : I → A → G) :
    average p (trim F ⊥) = average p F := by
  apply E_eq
  intro i _
  apply info_same
  intro x y
  rw [trim,trim,project_eq,AddSubgroup.mem_bot,sub_eq_zero]

theorem charge_at (ht : Binary G) (hf : LinearFamily F) (p : Law A)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hl : L ≤ 2*K)
    (hc : ∀ U : AddSubgroup G, c ≤ K*size U + L*average p (trim F U)) (i : I) :
    c ≤ K*(info p (F i) + 257*R (law p (F i)) (law p (F i))) +
      L*((average p F - after p F (F i)) + (average p F - info p (F i))) := by
  obtain ⟨U,hU⟩ := quotient_inverse ht (law p (F i))
  have hq : size U + 2*info p (fun a => project U (F i a)) ≤
      info p (F i) + 257*R (law p (F i)) (law p (F i)) := by
    rw [info,law_comp] at hU
    exact hU
  have he := trimmed_mean hf p U i
  have h₁ := mul_le_mul_of_nonneg_left hq hK
  have h₂ := mul_le_mul_of_nonneg_left he hL
  have h₃ := mul_le_mul_of_nonneg_right hl (info_nonneg p (fun a => project U (F i a)))
  linarith only [hc U,h₁,h₂,h₃]

theorem charge (ht : Binary G) (hf : LinearFamily F) (p : Law A)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hl : L ≤ 2*K)
    (hc : ∀ U : AddSubgroup G, c ≤ K*size U + L*average p (trim F U)) :
    c ≤ K*(average p F + 257*distance p F) + L*(average p F - first p F) := by
  have h := lower_E (p := coins I) fun i _ => charge_at ht hf p hK hL hl hc i
  simp only [E_add,E_sub,E_mul,E_const] at h
  unfold average first distance at *
  linarith only [h]

end LogRank.Dyad
