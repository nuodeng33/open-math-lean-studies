module

public import RankCompetition.TR05.BundleTop
public import RankCompetition.TR05.BundleFour

/-!
An explicit bound on any possible failure of the first numerical
test. For every admissible rank at a distance of two tail dimensions
from the real ambient quotient, this test passes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Radix.Doubles
variable {d r c h M : ℕ} {n : Fin d → ℕ} {i : Fin d}

theorem pay_of_gap (hc : 0 < c) (hh : 0 < h)
    (ha : r*(c+h) + 2*h*c ≤ c*M) : Pay c h M r := by
  let u := (r-1)/(2*c)
  have he : 2*c*u ≤ r := (Nat.mul_div_le (r-1) (2*c)).trans (Nat.sub_le r 1)
  have hl := Nat.mul_le_mul_left c (show (r+1)/2*2 ≤ r+1 by omega)
  have hp := Nat.mul_le_mul_left h he
  unfold Pay
  apply le_of_mul_le_mul_left _ hc
  obtain ⟨x,rfl⟩ : ∃ x,h=x+1 := ⟨h-1,by omega⟩
  rw [show 2*(x+1)-1=2*x+1 by omega]
  unfold u at hp
  nlinarith only [ha,hl,hp,Nat.zero_le (c*((r-1)/(2*c)))]

theorem four_axis (hd : d = 4) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hi : ∀ j, n j ≤ n i)
    (ha : r*(n i + height n (univ.erase i)) ≤ n i * size n (univ.erase i))
    (hc : 4 * height n (univ.erase i) * (n i + height n (univ.erase i)) ≤
        size n (univ.erase i)) : WorksAt n univ ((r+1)/2) := by
  have ht : (univ.erase i).card = 3 := by simp;omega
  obtain ⟨v,hu,hv,hw⟩ := initial_three hn ht hr (hn i) (fun j _ => hi j) ha hc
  exact lift_step hn (mem_univ i) (by have := tall hn (univ.erase i);omega) hu hv hw

end RankCompetition.TR05.Bundles
