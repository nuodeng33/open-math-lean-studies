module

public import RankCompetition.NR01.GaleSweepCorner

/-!
The direction hint may choose either of the two orientations. The certificate must test every unordered pair at the chosen vertex.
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

variable {v : ℕ} {y : Raw.Pivot} {Y Z : ℕ → ℕ}

theorem try_either (hc : Raw.atPivot p.deck v y (Raw.run p 28))
    {u w : ℕ} (hu : u < 5) (hw : w < 5) (hne : u ≠ w) :
    Raw.checkPair p.deck v y.x u w (Raw.run p 28) ∨
    Raw.checkPair p.deck v y.x w u (Raw.run p 28) := by
  rcases lt_or_gt_of_ne hne with he|he
  · have h := run_five (run_five hc hu) hw
    rw [Raw.pairOrder,ite_eq_left he] at h
    split at h
    · exact Or.inr h
    exact Or.inl h
  have h := run_five (run_five hc hw) hu
  rw [Raw.pairOrder,ite_eq_left he] at h
  split at h
  · exact Or.inl h
  exact Or.inr h

theorem reverse_pair (F : Fits E p.deck) (hp : allRejected p)
    (hy : Route E L Y) (hz : Route E L Z)
    (h₁ : Live Y L 0 v) (h₂ : Live Z L 0 v)
    (he : Y 1 = y.x) (hf : Z 1 = y.x) (hb : Y 0 = Z 2) (hd : Z 0 = Y 2)
    (hc : Raw.atPivot p.deck v y (Raw.run p 28)) : False := by
  have hl := hy.low
  obtain ⟨u,hu,ha⟩ := hz.go 1 (by omega)
  obtain ⟨w,hw,hx⟩ := hy.go 1 (by omega)
  change E.move (Z 1) u = Z 2 at ha
  change E.move (Y 1) w = Y 2 at hx
  rw [hf] at ha
  rw [he] at hx
  have hne : u ≠ w := by
    rintro rfl
    have := hy.inj 0 (by omega) 2 (by omega) (hb.trans (ha.symm.trans hx))
    omega
  rcases try_either hc hu hw hne with h|h
  · rw [← he] at ha hx h
    exact choose_pair hy F hp h₁ hu hw (ha.trans hb.symm) hx h
  rw [← hf] at ha hx h
  exact choose_pair hz F hp h₂ hw hu (hx.trans hd.symm) ha h

def Around (E : Board) (L : ℕ) (X : ℕ → ℕ) : Prop :=
  ∀ t < L, ∃ Y Z : ℕ → ℕ, Route E L Y ∧ Route E L Z ∧
    (∀ i, Y i = X ((t+L-1+i)%L)) ∧ (∀ i, Z i = X ((t+L+1-(i%L))%L))

theorem miss_pivot (H : Route E L X) (ha : Around E L X) (F : Fits E p.deck)
    (hp : allRejected p) (hv : Live X L 0 v)
    (hc : Raw.atPivot p.deck v y (Raw.run p 28)) (ht : t < L) : X t ≠ y.x := by
  intro he
  have hl := H.low
  obtain ⟨Y,Z,hy,hz,hy',hz'⟩ := ha t ht
  have h₁ : Live Y L 0 v := by
    intro i _ _
    rw [hy']
    exact hv _ (Nat.zero_le _) (Nat.mod_lt _ (by omega))
  have h₂ : Live Z L 0 v := by
    intro i _ _
    rw [hz']
    exact hv _ (Nat.zero_le _) (Nat.mod_lt _ (by omega))
  refine reverse_pair F hp hy hz h₁ h₂ ?_ ?_ ?_ ?_ hc
  · rw [hy',Nat.sub_add_cancel (by omega : 1 ≤ t+L),Nat.add_mod_right,Nat.mod_eq_of_lt ht,he]
  · rw [hz',Nat.mod_eq_of_lt (by omega : 1 < L),Nat.add_sub_cancel,
      Nat.add_mod_right,Nat.mod_eq_of_lt ht,he]
  · rw [hy',hz',add_zero,Nat.mod_eq_of_lt (by omega : 2 < L),
      show t+L+1-2=t+L-1 by omega]
  rw [hz',hy',Nat.zero_mod,Nat.sub_zero,show t+L-1+2=t+L+1 by omega]

end RankCompetition.NR01.Gale.Sweep
