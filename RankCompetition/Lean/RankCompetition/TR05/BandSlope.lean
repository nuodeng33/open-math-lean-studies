module

public import RankCompetition.TR05.BandWiden

/-!
Moving the largest mode away from a common smaller size
requires only the row inequality at the largest mode.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Envelope

variable {c h M b t d : ℕ} {S : Finset (Fin d)} {n a : Fin d → ℕ}

def Room (b h : ℕ) : Prop := 3*b ≤ h ∨ (11 ≤ b ∧ 3*b ≤ h+3)

theorem Room.tall (e : Room b h) : 2*b ≤ h := by unfold Room at e;omega

set_option maxHeartbeats 700000 in
theorem Room.start (e : Room b h) : b*slope b h 0 ≤ cubic b h := by
  unfold slope cubic
  rcases e with hu|⟨hb,hu⟩
  · obtain ⟨x,hx⟩ : ∃ x, h = 3*b+x := ⟨h-(3*b),by omega⟩
    rw [hx];ring_nf;omega
  obtain ⟨x,hx⟩ : ∃ x, b = x+11 := ⟨b-11,by omega⟩
  obtain ⟨y,hy⟩ : ∃ y, h = 3*x+30+y := ⟨h-(3*x+30),by omega⟩
  rw [hx,hy]
  ring_nf
  omega

theorem start_rows (hb : 1 ≤ b) (hh : 2*b ≤ h) (u : ℕ) :
    b*(10*h+2*b+2+4*u) ≤ 4*h*(b+u+h) := by
  obtain ⟨x,hx⟩ : ∃ x, h = 2*b+x := ⟨h-2*b,by omega⟩
  obtain ⟨y,hy⟩ : ∃ y, b = y+1 := ⟨b-1,by omega⟩
  rw [hx,hy]
  ring_nf
  omega

set_option maxHeartbeats 650000 in
theorem from_base (hb : 1 ≤ b) (hc : b ≤ c) (hh : Room b h)
    (e : Enough b h M) (hr : 4*h*(c+h) ≤ M) : Pack c b h M := by
  obtain ⟨u,hu⟩ : ∃ u, c = b+u := ⟨c-b,by omega⟩
  have ha : cubic b h ≤ (2*b-1)*M := by
    have he : (2*b-1)*M+M = 2*b*M := by
      rw [← Nat.succ_mul,show (2*b-1).succ=2*b by omega]
    unfold cubic
    nlinarith only [e.base,he]
  refine ⟨hh.tall,hr,?_,?_⟩
  · have hw : h*(2*h+1) ≤ M := by
      refine le_trans ?_ hr
      nlinarith only [Nat.mul_le_mul_left h (show 1 ≤ 4*c+2*h by omega)]
    rw [hu,show 2*(b+u)-1 = (2*b-1)+2*u by omega]
    unfold cubic at ha ⊢
    nlinarith only [ha,Nat.mul_le_mul_left u hw]
  have he := hh.start.trans ha
  rw [hu] at hr
  have hx := (start_rows hb hh.tall u).trans hr
  rw [hu,Nat.add_sub_cancel_left,show 2*(b+u)-1 = (2*b-1)+2*u by omega]
  unfold slope at he ⊢
  nlinarith only [he,Nat.mul_le_mul_left u hx]

end Envelope

end RankCompetition.TR05.Confluence.Band
