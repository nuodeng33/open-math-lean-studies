module

public import RankCompetition.TR05.TwinSchedule

/-!
At the specialization each pair uses a base and velocity in
its assigned plane. In another plane only its coefficient
perturbations can occur.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

namespace Plan

variable (P : Plan C D J I L) (s : Frame A B I)

def fixed (d : D) (c : C) :=
  if c = P.row (P.home d,false) then rise (s.w (P.slot d)) false
  else if c = P.row (P.home d,true) then rise (s.w (P.slot d)) true else 0

theorem assigned {j : J} {i : I} (h : P.home (P.order j (.inl i)) = j) :
    P.slot (P.order j (.inl i)) = i := by
  have he := P.here (P.order j (.inl i))
  rw [h] at he
  exact Sum.inl.inj ((P.order j).injective he)

theorem off (j : J) (l : L) : P.home (P.order j (.inr l)) ≠ j := by
  intro h
  have he := P.here (P.order j (.inr l))
  rw [h] at he
  exact Sum.inl_ne_inr ((P.order j).injective he)

theorem at_home {j : J} {i : I} (h : P.home (P.order j (.inl i)) = j) (b : Bool) :
    P.fixed s (P.order j (.inl i)) (P.row (j,b)) = rise (s.w i) b := by
  cases b <;> simp [fixed,h,P.assigned h]

theorem away {d : D} {j : J} (h : P.home d ≠ j) (b : Bool) :
    P.fixed s d (P.row (j,b)) = 0 := by
  simp [fixed,Ne.symm h]

def localVar (v : D → Node A B) (j : J) (i : I) :=
  if P.home (P.order j (.inl i)) = j then v (P.order j (.inl i)) else 0

theorem at_slot (v : D → Node A B) (d : D) :
    P.localVar v (P.home d) (P.slot d) = v d := by
  simp [localVar,P.here]

theorem local_check (v : D → Node A B) (hg : ∀ d, s.gauge (P.slot d) (v d) = 0)
    (j : J) (i : I) : s.gauge i (P.localVar v j i) = 0 := by
  by_cases h : P.home (P.order j (.inl i)) = j
  · have hw := hg (P.order j (.inl i))
    rw [P.assigned h] at hw
    simpa only [localVar,h,ite_true] using hw
  simp [localVar,h,Frame.gauge,check]

end Plan

end RankCompetition.TR05.Twin
