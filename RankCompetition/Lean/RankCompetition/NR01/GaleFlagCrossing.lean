module

public import RankCompetition.NR01.GaleFlagCycle

/-!
# Excluding singleton supports at crossing positions
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

theorem weight_le {u v : E} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (k : Fin 9) : u k * v k ≤ weight u v := by
  rw [weight_apply]
  exact single_le_sum (f := fun i => u i * v i)
    (fun _ _ => mul_nonneg (hu _) (hv _)) (mem_univ _)

theorem weight_single {k : Fin 9} (h : support x ∩ support y = {k}) :
    weight x y = x k * y k := by
  rw [weight_apply]
  apply sum_eq_single_of_mem k (mem_univ _)
  intro i _ hne
  by_contra hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  have hi : i ∈ support x ∩ support y := mem_inter.mpr ⟨mem_support.mpr h₁,mem_support.mpr h₂⟩
  rw [h,mem_singleton] at hi
  exact hne hi

namespace Cycle

variable {L : ℕ} [NeZero L] (C : Cycle V W u v b c L) {i j p q : Fin L} {k : Fin 9}

theorem noncross (h₁ : 0 < (j-i).val) (h₂ : (j-i).val ≤ (p-i).val)
    (h₃ : (p-i).val < (q-i).val)
    (h : support (C.X i).val ∩ support (C.Y p).val = {k})
    (h' : support (C.X j).val ∩ support (C.Y q).val = {k}) : False := by
  have hf := C.strict i j p q h₁ h₂ h₃
  rw [weight_single h,weight_single h'] at hf
  apply hf.not_ge
  have nx := fun a => (C.X a).property.1.2
  have ny := fun a => (C.Y a).property.1.2
  rw [show (C.X i).val k * (C.Y p).val k * ((C.X j).val k * (C.Y q).val k) =
    ((C.X i).val k * (C.Y q).val k) * ((C.X j).val k * (C.Y p).val k) by ring]
  exact mul_le_mul (weight_le (nx i) (ny q) k) (weight_le (nx j) (ny p) k)
    (mul_nonneg (nx j k) (ny p k))
    ((mul_nonneg (nx i k) (ny q k)).trans (weight_le (nx i) (ny q) k))

theorem rotate_cross (h₁ : 0 < (j-i).val) (h₂ : (j-i).val ≤ (p-1-i).val)
    (h₃ : (p-1-i).val < (q-1-i).val) :
    0 < (q-p).val ∧ (q-p).val ≤ (i-p).val ∧ (i-p).val < (j-p).val := by
  have hl : 1 < L := by omega
  have hp : (p-i).val = (p-1-i).val + 1 := by
    rw [show p-i = p-1-i+1 by abel,Fin.val_add,Fin.val_one',
      Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (by omega)]
  have hq : (q-p).val = (q-1-i).val - (p-1-i).val := by
    rw [show q-p = (q-1-i)-(p-1-i) by abel,Fin.val_sub,
      show L-(p-1-i).val+(q-1-i).val = L+((q-1-i).val-(p-1-i).val) by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have hi : (i-p).val = L-(p-i).val := by
    rw [show i-p = 0-(p-i) by abel,Fin.val_sub,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]
  have hj : (j-p).val = L-(p-i).val+(j-i).val := by
    rw [show j-p = (j-i)-(p-i) by abel,Fin.val_sub,Nat.mod_eq_of_lt (by omega)]
  omega

theorem noncross_dual (h₁ : 0 < (j-i).val) (h₂ : (j-i).val ≤ (p-1-i).val)
    (h₃ : (p-1-i).val < (q-1-i).val)
    (h : support (C.Y i).val ∩ support (C.X p).val = {k})
    (h' : support (C.Y j).val ∩ support (C.X q).val = {k}) : False := by
  obtain ⟨h₄,h₅,h₆⟩ := rotate_cross h₁ h₂ h₃
  exact C.noncross h₄ h₅ h₆ ((inter_comm _ _).trans h) ((inter_comm _ _).trans h')

theorem incident_excludes (hq : q = i ∨ q = i+1)
    (h : support (C.Y i).val ∩ support (C.X p).val = {k})
    (h' : support (C.Y j).val ∩ support (C.X q).val = {k}) : False := by
  have h₁ : k ∈ support (C.Y i).val := (mem_inter.mp
    (show k ∈ support (C.Y i).val ∩ support (C.X p).val by rw [h];simp)).1
  have h₂ : k ∈ support (C.X q).val := (mem_inter.mp
    (show k ∈ support (C.Y j).val ∩ support (C.X q).val by rw [h'];simp)).2
  exact disjoint_left.mp ((C.touch q i).mpr hq) h₂ h₁

end Cycle


end RankCompetition.NR01.Gale.Flag
