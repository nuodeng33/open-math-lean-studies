module

public import RankCompetition.TR05.BundleStep
public import RankCompetition.TR05.BundleVolume
public import RankCompetition.TR05.BundleLast

/-!
Removing a largest remaining mode. Only the last division with
three factors left needs a separate rounding argument.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

variable {d h l q s c M k v : ℕ} {n : Fin d → ℕ} {T : Finset (Fin d)}

theorem strip_low (hs : 4*c ≤ s) (hh : 3 ≤ h) (hu : 4*h ≤ M+4)
    (hw : Window s (c*M) k) :
    k*2 + (2*h-1) ≤ M := by
  have he : 8*(k-1) < M := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le c)
    have hv := Nat.mul_le_mul_right (k-1) hs
    nlinarith only [hv,hw.2]
  by_cases hk : 2 ≤ k <;> omega

theorem strip_high (hh : 0 < h) (hs : 2*h+c ≤ s) (hc : 2 ≤ c)
    (hw : Window s (c*M) k) (hv : Window s M v) (hj : 2 ≤ v) :
    k*2 + v*(2*h-1) ≤ M := by
  have hm : 2*s < M := by
    have he := Nat.mul_le_mul_left (2*s) (show 1 ≤ v-1 by omega)
    have := hv.2
    omega
  refine row_charge (by omega) hh hw hv ?_
  have h₀ := Nat.mul_le_mul_left (2*h+1) (show 2*s-1 ≤ M by omega)
  have h₁ := Nat.mul_le_mul_right M
    (show (2*c+2*h-1)+(2*h+1) ≤ 2*s by omega)
  rw [Nat.add_mul] at h₁
  exact le_trans (Nat.add_le_add_left h₀ _) h₁

theorem strip_budget (hn : ∀ i, 2 ≤ n i)
    (hc : 2 ≤ c) (hh : 3 ≤ T.card) (hu : height n T ≤ T.card*(c-1))
    (hq : 0 < q) (ht : 12 ≤ T.card+1+q) (hs : height n T + c + q*(c-1) ≤ s)
    (hw : Window s (c * size n T) k) (hv : Window s (size n T) v) :
    k*2 + v*(2*height n T-1) ≤ size n T := by
  have hp := tall hn T
  by_cases he : 4 ≤ T.card
  · exact row_charge (by omega) (by omega) hw hv
      (spread hc (by omega) hq hs hu (surplus he hq ht hp (volume hn (by omega))))
  have hf : T.card = 3 := by omega
  have hg := Nat.mul_le_mul_right (c-1) (show 8 ≤ q by omega)
  have hm := excess hn T
  rw [hf] at hu hm
  norm_num at hm
  by_cases hj : 2 ≤ v
  · exact strip_high (by omega) (by omega) hc hw hv hj
  rw [show v=1 by have := hv.1;omega,one_mul]
  exact strip_low (by omega) (by omega) (by omega) hw

end RankCompetition.TR05.Bundles
