module

public import RankCompetition.TR05.JetDuoRange

/-!
Capacity for lifting a full partition, and a lower bound when many axes are added.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Replicate

variable {d c t h k u r v M w : ℕ} {n : Fin d → ℕ} {T : Finset (Fin d)}

theorem repeat_count (hh : 1 ≤ h) (hu : 1 ≤ u)
    (hw : (h+u+1)*(h+u+k) ≤ M)
    (he : r*(h+u+1) ≤ v*M) :
    ∃ t, 2 ≤ t ∧ r ≤ v*t ∧ t ≤ M/(h+1) ∧ t*(u+h)+k ≤ M := by
  let t := M/(h+u+1)
  have hx : h+u+k ≤ t := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < h+u+1)).mpr
    rwa [mul_comm]
  have hb : t*(h+u+1) ≤ M := Nat.div_mul_le_self _ _
  have hc : (t+1)*(u+h)+k ≤ M := by
    rw [mul_add t (h+u),mul_one] at hb
    rw [Nat.succ_mul,add_comm u h]
    omega
  refine ⟨t+1,by omega,?_,?_,hc⟩
  · have hl : M ≤ (t+1)*(h+u+1) := by
      rw [Nat.succ_mul,mul_comm t]
      have := Nat.mod_add_div M (h+u+1)
      have := Nat.mod_lt M (by omega : 0<h+u+1)
      unfold t
      omega
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<h+u+1)
    rw [mul_assoc]
    exact he.trans (Nat.mul_le_mul_left v hl)
  exact (Nat.le_div_iff_mul_le (by omega : 0<h+1)).mpr
    ((Nat.mul_le_mul_left _ (by omega : h+1 ≤ u+h)).trans (by omega))

theorem grow (hw : 3 ≤ w) (hk : k ≤ w) (h : 1 ≤ k) :
    (w+(k-1))^2 ≤ k*w^2 := by
  have he : k-1+1=k := by omega
  have hu : (k-1)^2 ≤ (k-1)*w := by rw [sq];exact Nat.mul_le_mul_left _ (by omega)
  have hv : 3*w ≤ w^2 := by nlinarith
  nlinarith only [hu,Nat.mul_le_mul_left (k-1) hv, congrArg (fun t => t*w^2) he]


theorem at_least (hn : ∀ i ∈ T, 1 ≤ n i) :
    (∑ i ∈ T, (n i-1))+1 ≤ ∏ i ∈ T, n i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hu := ih (fun j hj => hn j (mem_insert_of_mem hj))
    have ha := hn i (mem_insert_self _ _)
    rw [prod_insert hi,sum_insert hi]
    refine le_trans ?_ (Nat.mul_le_mul_left (n i) hu)
    rw [Nat.mul_succ]
    have hv := Nat.mul_le_mul_right (∑ j ∈ T, (n j-1)) ha
    rw [one_mul] at hv
    omega

theorem extra (hc : 3 ≤ c) (hn : ∀ i ∈ T, 1 ≤ n i) (hm : ∀ i ∈ T, n i ≤ c)
    (ht : c ≤ ∑ i ∈ T, (n i-1)) :
    (3*c+∑ i ∈ T, (n i-1))^2 ≤ (∏ i ∈ T, n i)*(16*c) := by
  induction T using Finset.induction_on with
  | empty => simp at ht;omega
  | @insert i T hi ih =>
    have hv := at_least hn
    have he := hm _ (mem_insert_self _ _)
    rw [sum_insert hi] at ht ⊢
    rw [sum_insert hi] at hv
    by_cases hu : c ≤ ∑ j ∈ T, (n j-1)
    · have hx := ih (fun j hj => hn j (mem_insert_of_mem hj)) (fun j hj => hm j (mem_insert_of_mem hj)) hu
      rw [prod_insert hi,mul_assoc,add_comm (n i-1),← add_assoc]
      exact (grow (by omega) (he.trans (by omega))
        (hn _ (mem_insert_self _ _))).trans (Nat.mul_le_mul_left _ hx)
    let z := (n i-1)+∑ j ∈ T, (n j-1)
    have hz : z ≤ 2*c := by unfold z;omega
    change c ≤ z at ht
    change (3*c+z)^2 ≤ _
    have hb : z+1 ≤ ∏ j ∈ insert i T, n j := hv
    refine le_trans ?_ (Nat.mul_le_mul_right (16*c) hb)
    have h₁ := Nat.mul_le_mul_right (z-c) (show z ≤ 9*c by omega)
    have hw : (3*c+z)^2 ≤ z*(16*c) := by
      nlinarith only [h₁,congrArg (fun x => x*z) (Nat.sub_add_cancel ht),
        congrArg (fun x => 9*c*x) (Nat.sub_add_cancel ht)]
    exact hw.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

end RankCompetition.TR05.Jet.Replicate
