module

public import RankCompetition.NR01.GaleSweepFinish

/-!
The initial state of a pivot records two consecutive edges and three distinct supports. Both edges are read from the middle vertex.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

open Bits

variable {E : Board} {L i j k l t r : ℕ} {X : ℕ → ℕ}
variable {d : Raw.Deck} {s : Raw.State} {p : Raw.Plan}

variable {u w v : ℕ}

theorem Live.without (H : Route E L X) (hv : Live X L 0 v) :
    Live X L 3 (Raw.drop (Raw.drop (Raw.drop v (X 1)) (X 0)) (X 2)) := by
  intro j hj hl
  have hh : 25 ≤ L := H.low
  have hn (a : ℕ) (ha : a < 3) : X j ≠ X a :=
    fun he => by have := H.inj _ hl _ (by omega : a < L) he; omega
  have hb := H.bound hl
  apply live_remove hb _ (hn 2 (by decide))
  apply live_remove hb _ (hn 0 (by decide))
  exact live_remove hb (hv _ (by omega) hl) (hn 1 (by decide))

theorem first_two (E : Board) (X : ℕ → ℕ) :
    Tracks E X 2 ⟨lhs E X 0 ||| lhs E X 1, lhs E X 0 &&& rhs E X 1, 0⟩ := by
  simpa only [advance,empty,Nat.zero_or,Nat.zero_and] using (Tracks.init E X).step.step

theorem corner (H : Route E L X) (F : Fits E d) (hv : Live X L 0 v)
    (hu : u < 5) (hw : w < 5)
    (ha : E.move (X 1) u = X 0) (hb : E.move (X 1) w = X 2) :
    AtStep E L X 2 (Raw.triple d v (X 0) (X 1) (X 2) u w) := by
  have hL := H.low
  have hi : 1 < L := by omega
  have hj : 2 < L := by omega
  refine ⟨hj,rfl,rfl,hv.without H,?_,?_⟩
  · have ha' := (F.arc _ (H.valid _ hi) u hu).2.1
    rw [ha,united,Nat.or_comm] at ha'
    obtain ⟨_,ha₁,hb₁⟩ := F.edge H hi hw hb
    change Tracks E X 2
      ⟨Raw.pos (entry d (X 1) u) ||| Raw.pos (entry d (X 1) w),
       Raw.pos (entry d (X 1) u) &&& Raw.neg (entry d (X 1) w),0⟩
    rw [ha',ha₁,hb₁]
    exact first_two E X
  change Prefix E X 2
    (Raw.write d (Raw.write d (Raw.tile d (X 0)) (X 0) (X 1) 0) (X 1) (X 2) 1)
  have hz := H.valid 0 (by omega)
  have h₁ := H.valid 1 hi
  rw [F.tile _ hz,F.add hz h₁,F.add h₁ (H.valid _ hj)]
  exact ((Prefix.start H).next H (by omega)).next H hi

theorem choose_pair (H : Route E L X) (F : Fits E p.deck) (hp : allRejected p)
    (hv : Live X L 0 v) (hu : u < 5) (hw : w < 5)
    (ha : E.move (X 1) u = X 0) (hb : E.move (X 1) w = X 2)
    (hc : Raw.checkPair p.deck v (X 1) u w (Raw.run p 28)) : False := by
  have hL := H.low
  have h0 := H.valid 1 (by omega)
  have h1 : Raw.neighbor p.deck (X 1) u = X 0 := (F.arc _ h0 u hu).1.trans ha
  have h2 : Raw.neighbor p.deck (X 1) w = X 2 := (F.arc _ h0 w hw).1.trans hb
  have h3 : X 0 ≠ X 2 := fun he => by have := H.inj 0 (by omega) 2 (by omega) he;omega
  have h4 : Raw.isFree v (X 0) = true := hv _ le_rfl (by omega)
  have h5 : Raw.isFree v (X 2) = true := hv _ (by decide) (by omega)
  apply (corner H F hv hu hw ha hb).reject H F hp (u:=28) (by decide)
  simpa only [Raw.checkPair,h1,h2,h4,h5,Bool.not_true,
    (beq_eq_false_iff_ne.mpr h3),Bool.false_or] using hc

end RankCompetition.NR01.Gale.Sweep
