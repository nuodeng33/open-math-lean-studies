module

public import RankCompetition.TR05.BundleIterate

/-!
For twelve or more modes the remaining recursive steps can be paid
for automatically. Only the first split has to pass a numerical test.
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
variable {d r s k c h M : ℕ} {n : Fin d → ℕ} {i : Fin d}

def Pay (c h M r : ℕ) := (r+1)/2*2 + ((r-1)/(2*c)+1)*(2*h-1) ≤ M

theorem window_top (hr : 2 ≤ r) (hc : 0 < c) (ha : r*(c+h) ≤ c*M) :
    (r+1)/2 ≤ c*((r-1)/(2*c)+1) ∧ Window (c+h) M ((r-1)/(2*c)+1) := by
  obtain ⟨h₁,h₂⟩ := div_ceil r (2*c) (by omega) (by omega)
  refine ⟨?_,Nat.succ_pos _,?_⟩
  · rw [mul_assoc] at h₂
    omega
  rw [Nat.add_sub_cancel]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le c)
  have he := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ (show 0 < c+h by omega)) ha
  convert he using 1
  ring

theorem pay_of_room (hr : 2 ≤ r) (hc : 0 < c) (hh : 0 < h)
    (ha : r*(c+h) ≤ c*M) (hm : 4*h*(c+h) ≤ M) : Pay c h M r := by
  obtain ⟨q,_,hv,hh⟩ := plan_rows hc hh hr ha hm
  have hq : (r-1)/(2*c)+1 ≤ q := by
    apply Nat.div_lt_iff_lt_mul (show 0 < 2*c by omega) |>.mpr
    rw [mul_comm q,mul_assoc]
    omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _).trans hh

theorem automatic (hd : 12 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hi : ∀ j, n j ≤ n i)
    (ha : r*(n i + height n (univ.erase i)) ≤ n i * size n (univ.erase i))
    (hc : Pay (n i) (height n (univ.erase i)) (size n (univ.erase i)) r) :
    WorksAt n univ ((r+1)/2) := by
  have hu := hn i
  have hs : (univ.erase i).card + 1 = d := by simpa using card_erase_add_one (mem_univ i)
  obtain ⟨hk,hw⟩ := window_top hr (by omega : 0 < n i) ha
  refine lift_step hn (mem_univ i) (by have := tall hn (univ.erase i);omega) hk hc ?_
  refine iterate hn (q:=1) (by omega) (by omega) (by decide) ?_ hw
  intro j _
  have := hi j
  omega

end RankCompetition.TR05.Bundles
