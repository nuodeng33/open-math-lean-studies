module

public import LogRank.RigidBudget
public import LogRank.RigidLink

/-! One quadratic count controls every later ratio, and the count is hereditary on the row side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rigid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Layers Layers.Split
variable {X Y Z : Type} {r k d n m s L : ℕ} {f : X → Y → Bool}

open Halo

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem smaller_curve (h : inc f 1 ≤ L.choose 2) (hd : 1 ≤ d) :
    finrank ℝ (degree f (d+1)) * volume L d ≤
      finrank ℝ (degree f d) * volume L (d+1) := by
  obtain ⟨F,hF,hs,hm,hi⟩ := staircase_inc f
  rw [hm,hm]
  rcases le_total ((Paths.signed f).rank) (L+1) with ht|ht
  · exact mass_step hF (by omega) _
  rw [hi] at h
  exact cumstep (by rwa [hs]) h (fun j hj => link_from_two hF h hj) hd

theorem smaller_rate (h : inc f 1 ≤ L.choose 2) (hd : 1 ≤ d) :
    (finrank ℝ (degree f (d+1)) : ℝ) ≤ rate L d * finrank ℝ (degree f d) := by
  unfold rate
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast volume_pos L d : (0:ℝ) < volume L d),
    mul_comm (volume L (d+1):ℝ)]
  exact_mod_cast smaller_curve h hd

theorem later (h : inc f k ≤ L.choose (k+1)) (hd : k ≤ d) :
    inc f d ≤ L.choose (d+1) := by
  obtain ⟨F,hF,_,_,hi⟩ := staircase_inc f
  rw [hi] at h ⊢
  exact link_count hF (Nat.succ_pos k) h (Nat.succ_le_succ hd)

theorem width_bound (f : X → Y → Bool) (h : inc f 1 ≤ L.choose 2) (hd : 1 ≤ d) :
    finrank ℝ (degree f d) + (L+1) ≤ volume L d + max (Paths.signed f).rank (L+1) := by
  obtain ⟨F,_,hs,hm,hi⟩ := staircase_inc f
  rw [hm]
  induction d,hd using Nat.le_induction with
  | base =>
    rw [hs,volume_succ,volume_zero,Nat.choose_one_right]
    omega
  | succ d hd ih =>
    rw [mass_succ,volume_succ]
    have hb := later h hd
    rw [hi] at hb
    omega

end LogRank.Rigid
