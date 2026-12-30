module

public import LogRank.DyadReveal

/-! The two entropy tests force the mean to vanish at a stationary
posterior. Every observation is consequently constant on its support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup I] {K L : ℝ} {F : I → A → G} {p : Law A}

theorem Stationary.vanish [AddCommGroup G] (hs : Stationary p F K L) (ht : Binary G) (hf : LinearFamily F)
    (hK : 0 ≤ K) (hl : K+3088 ≤ L) (hu : L ≤ 2*K) : average p F = 0 := by
  have hL : 0 ≤ L := by linarith only [hl,hK]
  have hh := hs.total ht hf hK hL hu
  have h₀ := average_nonneg p F
  have h₁ := hs.one
  have h₂ := hs.two
  have hd := first_le p F
  have hk' : K ≤ L := by linarith only [hl]
  have h₃ := mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr hd)
  have h₄ := mul_le_mul_of_nonneg_left hd hK
  have h₅ := mul_le_mul_of_nonneg_left hd hL
  have h₆ := mul_le_mul_of_nonneg_right hl h₀
  apply le_antisymm _ h₀
  linarith only [hh,h₁,h₂,h₃,h₄,h₅,h₆]

theorem average_zero (h : average p F = 0) (i : I) : info p (F i) = 0 := by
  have he : E (coins I) (fun _ => 0) = E (coins I) (fun j => info p (F j)) :=
    (E_const (coins I) 0).trans h.symm
  exact (E_tight (fun _ _ => info_nonneg _ _) he i (coins_pos i)).symm

theorem constant_on (h : average p F = 0) (i : I) {a b : A}
    (ha : 0 < p.val a) (hb : 0 < p.val b) : F i a = F i b :=
  info_zero p (F i) (average_zero h i) ha hb

end LogRank.Dyad
