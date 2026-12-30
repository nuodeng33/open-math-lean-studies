module

public import LogRank.DyadCharge

/-! A posterior at a finite minimum cannot lower its cost by revealing
a label and then passing to any further quotient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup I] [AddCommGroup G] {K L : ℝ} {F : I → A → G} {p : Law A}

def Stationary (p : Law A) (F : I → A → G) (K L : ℝ) : Prop :=
  ∀ {B : Type} [Fintype B] (Y : A → B) (b : B), 0 < (law p Y).val b →
    ∀ U : AddSubgroup G, L*average p F ≤
      -log ((law p Y).val b) + K*size U + L*average (fiber p Y b) (trim F U)

theorem Stationary.reveal (hs : Stationary p F K L) (Y : A → B) :
    L*average p F ≤ info p Y + L*after p F Y := by
  rw [← average_fiber,← E_mul,info,H_eq,← E_add]
  apply lower_E
  intro b hb
  simpa only [average_bot,size,AddSubgroup.card_bot,Nat.cast_one,log_one,mul_zero,add_zero]
    using hs Y b hb ⊥

theorem Stationary.one (hs : Stationary p F K L) :
    L*(average p F - first p F) ≤ average p F := by
  have h := lower_E (p := coins I) fun i _ => hs.reveal (F i)
  rw [E_add,E_mul] at h
  unfold first average at *
  linarith only [h]

theorem Stationary.two (hs : Stationary p F K L) :
    L*(average p F - second p F) ≤ 2*average p F := by
  have h (i j : I) : L*average p F ≤
      (info p (F i) + info p (F j)) + L*after p F (fun a => (F i a,F j a)) :=
    (hs.reveal (fun a => (F i a,F j a))).trans
      (add_le_add (joint_le p (F i) (F j)) le_rfl)
  have he := lower_E (p := coins I) fun i _ => lower_E (p := coins I) fun j _ => h i j
  simp only [E_add,E_mul,E_const] at he
  unfold average second at *
  linarith only [he]

theorem Stationary.split (hs : Stationary p F K L) (ht : Binary G) (hf : LinearFamily F)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hl : L ≤ 2*K) (i : I) :
    L*average p F ≤ info p (F i) +
      (K*(after p F (F i) + 257 * E (law p (F i)) (fun b => distance (fiber p (F i) b) F)) +
        L*(after p F (F i) - E (coins I) (fun j =>
          after p F (fun a => (F i a,F j a))))) := by
  rw [← first_fiber,← average_fiber,info,H_eq]
  rw [← E_mul,← E_add,← E_mul,← E_sub,← E_mul,← E_add,← E_add]
  apply lower_E
  intro b hb
  rw [← sub_le_iff_le_add']
  apply charge ht hf _ hK hL hl
  intro U
  linarith only [hs (F i) b hb U]

theorem Stationary.total (hs : Stationary p F K L) (ht : Binary G) (hf : LinearFamily F)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hl : L ≤ 2*K) :
    L*average p F ≤ average p F +
      (K*(first p F + 257 * (12 * (average p F - first p F))) +
        L*(first p F - second p F)) := by
  have hh := lower_E (p := coins I) fun i _ => hs.split ht hf hK hL hl i
  rw [E_add,E_add,E_mul,E_add,E_mul,E_mul,E_sub] at hh
  exact hh.trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (distance_bound ht hf p) (by norm_num))) hK) le_rfl))

end LogRank.Dyad
