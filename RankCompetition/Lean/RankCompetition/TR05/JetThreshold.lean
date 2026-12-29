module

public import RankCompetition.TR05.JetCount

/-!
Explicit sufficient thresholds for equal dimensions, propagated to all higher orders.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
variable {c h M t u : ℕ}

set_option maxHeartbeats 600000 in
theorem RoomForRows.next (e : RoomForRows c h M) (hc : 3 ≤ c) (hh : 3*(c-1) ≤ h) :
    RoomForRows c (h+(c-1)) (M*c) := by
  have ha : (h+(c-1)-1)*(c+(h+(c-1)-1))+1 ≤ 3*((h-1)*(c+(h-1))+1) := by
    obtain ⟨x,rfl⟩ : ∃ x, c=x+3 := ⟨c-3,by omega⟩
    obtain ⟨y,rfl⟩ : ∃ y, h=3*x+6+y := ⟨h-(3*x+6),by omega⟩
    rw [show x+3-1=x+2 by omega,show 3*x+6+y-1=3*x+5+y by omega,
      show 3*x+6+y+(x+2)-1=4*x+7+y by omega]
    ring_nf;omega
  have hb : (h+(c-1))*(h+(c-1)+1)*(c+(h+(c-1))) ≤ 3*(h*(h+1)*(c+h)) := by
    obtain ⟨x,y,hx,hy⟩ : ∃ x y, c=x+3 ∧ h=3*x+6+y := ⟨c-3,h-3*(c-1),by omega,by omega⟩
    rw [hx,hy,show x+3-1=x+2 by omega]
    ring_nf;omega
  constructor
  · exact ha.trans ((Nat.mul_le_mul hc e.rows).trans (Nat.mul_comm _ _).le)
  have ht := Nat.mul_le_mul hc (Nat.le_refl (h*(h+1)*(c+h)))
  have he := Nat.mul_le_mul_left c e.centers
  nlinarith only [ht,hb,he]

theorem RoomForRows.grow (hc : 3 ≤ c) (ht : 3 ≤ t) (hu : t ≤ u)
    (e : RoomForRows c (t*(c-1)) (c^t)) :
    RoomForRows c (u*(c-1)) (c^u) := by
  induction u,hu using Nat.le_induction with
  | base => exact e
  | succ u hu ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.next hc (Nat.mul_le_mul_right _ (ht.trans hu))

set_option maxHeartbeats 800000 in
theorem equal_4 (hc : 35 ≤ c) (ht : 3 ≤ t) :
    RoomForRows c (t*(c-1)) (c^t) := by
  apply RoomForRows.grow (by omega) (by decide : 3 ≤ 3) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+35 := ⟨c-35,by omega⟩
  rw [hx,show x+35-1 = x+34 by omega]
  constructor
  · rw [show 3*(x+34)-1=3*x+101 by omega]
    ring_nf;omega
  ring_nf;omega

set_option maxHeartbeats 800000 in
theorem equal_5 (hc : 9 ≤ c) (ht : 4 ≤ t) :
    RoomForRows c (t*(c-1)) (c^t) := by
  apply RoomForRows.grow (by omega) (by decide : 3 ≤ 4) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+9 := ⟨c-9,by omega⟩
  rw [hx,show x+9-1 = x+8 by omega]
  constructor
  · rw [show 4*(x+8)-1=4*x+31 by omega]
    ring_nf;omega
  ring_nf;omega

set_option maxHeartbeats 800000 in
theorem equal_6 (hc : 5 ≤ c) (ht : 5 ≤ t) :
    RoomForRows c (t*(c-1)) (c^t) := by
  apply RoomForRows.grow (by omega) (by decide : 3 ≤ 5) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+5 := ⟨c-5,by omega⟩
  rw [hx,show x+5-1 = x+4 by omega]
  constructor
  · rw [show 5*(x+4)-1=5*x+19 by omega]
    ring_nf;omega
  ring_nf;omega

set_option maxHeartbeats 800000 in
theorem equal_7 (hc : 4 ≤ c) (ht : 6 ≤ t) :
    RoomForRows c (t*(c-1)) (c^t) := by
  apply RoomForRows.grow (by omega) (by decide : 3 ≤ 6) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+4 := ⟨c-4,by omega⟩
  rw [hx,show x+4-1 = x+3 by omega]
  constructor
  · rw [show 6*(x+3)-1=6*x+17 by omega]
    ring_nf;omega
  ring_nf;omega

set_option maxHeartbeats 800000 in
theorem equal_8 (hc : 3 ≤ c) (ht : 7 ≤ t) :
    RoomForRows c (t*(c-1)) (c^t) := by
  apply RoomForRows.grow (by omega) (by decide : 3 ≤ 7) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+3 := ⟨c-3,by omega⟩
  rw [hx,show x+3-1 = x+2 by omega]
  constructor
  · rw [show 7*(x+2)-1=7*x+13 by omega]
    ring_nf;omega
  ring_nf;omega

end RankCompetition.TR05.Jet
