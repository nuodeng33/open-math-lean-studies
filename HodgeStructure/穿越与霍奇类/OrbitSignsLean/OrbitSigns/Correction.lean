import OrbitSigns.Sharp

namespace OrbitSigns
open Finset

variable {N I : Type*} [AddGroup N] [Fintype I] (φ : I → N →+ Bit)
variable (t : I → Bit) (w : I → ℕ)

def Repair (e : I → Bit) : Prop :=
  ∀ S : Finset I, Closed φ S → ∑ i ∈ S, e i = ∑ i ∈ S, t i

def penalty (e : I → Bit) : ℤ :=
  ∑ i, if e i = 0 then (0 : ℤ) else (w i : ℤ)

def errorBits (n : N) (b : Bit) (i : I) : Bit := t i - (φ i n + b)

theorem repair_iff (e : I → Bit) :
    Repair φ t e ↔ Test φ (t - e) := by
  rw [test_iff]
  simp only [Repair, Pi.sub_apply, sum_sub_distrib, sub_eq_zero]
  exact forall_congr' (fun _ => forall_congr' fun _ => eq_comm)

theorem repair_error (n : N) (b : Bit) : Repair φ t (errorBits φ t n b) := by
  rw [repair_iff]
  exact ⟨n,b,fun i => by simp [errorBits]⟩

theorem penalty_error (n : N) (b : Bit) :
    penalty w (errorBits φ t n b) = loss φ t w n b := by
  apply sum_congr rfl
  intro i _
  unfold errorBits
  exact if_congr (sub_eq_zero.trans eq_comm) rfl rfl

theorem repair_witness {e : I → Bit} (he : Repair φ t e) :
    ∃ n b, penalty w e = loss φ t w n b := by
  obtain ⟨n,b,h⟩ := (repair_iff φ t e).mp he
  refine ⟨n,b,?_⟩
  rw [← penalty_error]
  have heq : e = errorBits φ t n b := by
    ext i
    simp [errorBits, h]
  rw [heq]

def Best (e : I → Bit) : Prop :=
  Repair φ t e ∧ ∀ e', Repair φ t e' → penalty w e ≤ penalty w e'

theorem best_exists : ∃ e, Best φ t w e := by
  classical
  let S := univ.filter (Repair φ t)
  have hS : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _, repair_error φ t 0 0⟩⟩
  obtain ⟨e,he,hmin⟩ := Finset.exists_min_image S (penalty w) hS
  exact ⟨e, (mem_filter.mp he).2, fun e' h => hmin e' (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem best_level {e : I → Bit} (he : Best φ t w e) :
    Extreme φ t w (weight w - 2 * penalty w e) := by
  have hu (n : N) : |score φ t w n| ≤ weight w - 2 * penalty w e := by
    obtain ⟨b,hb⟩ := choose_direction φ t w n
    have ho := he.2 _ (repair_error φ t n b)
    rw [penalty_error] at ho
    omega
  obtain ⟨n,b,hb⟩ := repair_witness φ t w he.1
  have hlo := loss_lower φ t w n b
  exact ⟨hu,n,by have := hu n; omega⟩

end OrbitSigns
