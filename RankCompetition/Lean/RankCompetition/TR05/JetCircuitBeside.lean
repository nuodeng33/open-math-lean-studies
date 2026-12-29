module

public import RankCompetition.TR05.JetCircuitCorner
public import RankCompetition.TR05.JetDuoOverlapPivot

/-!
Reuse the interior of a rectangle when two rows remain available on its boundary.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}


namespace Layout
variable {a b : ℕ} {ha : 0<a} {hb : 0<b}
    {L : Layout I} {i j k : I} {z : I → Seed (Fin a) (Fin b)}

theorem beside (hab : a ≤ b) (he : L.extra k = true) (hs : L.side k = j)
    (hb' : L.bypass k = false) (hx : L.size k+L.size j ≤ a) (ht : L.size i+L.size j+2 ≤ a)
    (hz : z k = sample (corner ha (L.s k)) (corner hb (L.s k)) (L.s k))
    (h : Stock (L.least z j) d (L.pairRegion i j ha hb)) :
    d + (L.size k + L.second k) ≤ finrank ℝ (L.least z j) := by
  have hu : L.size k = L.s k+1 := by simp [size,he]
  have hq := L.smallest z j
  have hd : L.size j+L.s k+1 ≤ a := by omega
  have hp : L.size j+L.size i+2 ≤ a := by omega
  have h₁ := corner_distinct (ha:=ha) (s:=L.s k) (by omega)
  have h₂ := corner_distinct (ha:=hb) (s:=L.s k) (by omega)
  have hr := hq.rim hz he hs h₁ h₂
  have hv := h.join hr (gate hab hd hp)
  have hw := Duo.reserve_diag hv (h₁.down (Nat.le_succ _)) (h₂.down (Nat.le_succ _))
    (hq.diag_in hz) (free hab hd hp)
  rw [second,hu]
  simp only [hb',Bool.false_eq_true,ite_false]
  omega

end Layout

end Circuit

end RankCompetition.TR05.Jet
