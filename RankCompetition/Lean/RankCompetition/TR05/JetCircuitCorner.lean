module

public import RankCompetition.TR05.JetCircuitRim

/-!
One free row for diagonal pivots and a second free row for the arm of the singleton.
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


variable {a b : ℕ} {ha : 0<a} {hb : 0<b}

def corner (ha : 0<a) (s k : ℕ) := late ha (if k=s then 0 else k+1)

theorem corner_distinct (h : s+1 ≤ a) : Distinct (corner ha s) (s+1) := by
  intro i hi j hj he
  unfold corner at he
  have := late_distinct (ha:=ha) h _ (by split <;> omega) _ (by split <;> omega) he
  split_ifs at this <;> omega

theorem corner_band {x : Fin a} (hh : band (corner ha s) (s+1) x) :
    band (late ha) (s+1) x := by
  obtain ⟨i,hi,rfl⟩ := hh
  exact ⟨if i=s then 0 else i+1,by split <;> omega,rfl⟩

namespace Layout
variable {L : Layout I} {i j : I}

theorem gate (hab : a ≤ b) (hw : L.size j+s+1 ≤ a) (ht : L.size j+L.size i+2 ≤ a)
    (x : Fin a) (y : Fin b) (h : L.pairRegion i j ha hb x y)
    (u : rim (corner ha s) (corner hb s) s x y) : False := by
  rcases h with h|h
  · exact own_side (k:=s+1) hab (by omega) x y h ⟨corner_band u.1.1,corner_band u.1.2⟩
  rcases u.2 with rfl|rfl
  · exact opposite (k:=1) (by omega) h.1.1 ⟨0,by decide,by simp [corner]⟩
  exact opposite (k:=1) (by omega) h.1.2 ⟨0,by decide,by simp [corner]⟩

theorem free (hab : a ≤ b) (hw : L.size j+s+1 ≤ a) (ht : L.size j+L.size i+2 ≤ a)
    (k : ℕ) (hk : k < s) :
    ¬(L.pairRegion i j ha hb (corner ha s 0) (corner hb s k) ∨
      rim (corner ha s) (corner hb s) s (corner ha s 0) (corner hb s k)) := by
  rintro ((h|h)|h)
  · exact own_side (k:=s+1) hab (by omega) _ _ h
      ⟨corner_band ⟨0,by omega,rfl⟩,corner_band ⟨k,by omega,rfl⟩⟩
  · exact opposite (k:=2) ht h.1.1 ⟨1,by decide,by simp [corner,show 0 ≠ s by omega]⟩
  rcases h.2 with he|he
  · exact avoid_last (corner_distinct (ha:=ha) (s:=s) (by omega)) ⟨0,by omega,he⟩
  exact avoid_last (corner_distinct (ha:=hb) (s:=s) (by omega)) ⟨k,hk,he⟩

end Layout

end Circuit

end RankCompetition.TR05.Jet
