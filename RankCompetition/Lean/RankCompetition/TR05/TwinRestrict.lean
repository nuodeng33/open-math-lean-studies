module

public import RankCompetition.TR05.TwinControl
public import RankCompetition.TR05.TwinSystem

/-!
Restrict a vector in the kernel to one active plane. The assignments
in an extended test that actually live elsewhere have zero motion.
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

def data (w : ArrayData A B C D) (j : J) : PlaneData A B I L :=
  (P.localVar w.1 j,
    fun i b => w.2 (P.order j (.inl i)) (P.row (j,b)),
    fun l b => w.2 (P.order j (.inr l)) (P.row (j,b)))

variable (z : D → Node A B) (w : ArrayData A B C D)

theorem local_entry (j : J) (b : Bool) (x : A) (y : B) (i : I) :
    entry (z (P.order j (.inl i))) (P.localVar w.1 j i) (rise (s.w i) b)
      (w.2 (P.order j (.inl i)) (P.row (j,b))) x y =
    entry (z (P.order j (.inl i))) (w.1 (P.order j (.inl i)))
      (P.fixed s (P.order j (.inl i)) (P.row (j,b)))
      (w.2 (P.order j (.inl i)) (P.row (j,b))) x y := by
  by_cases h : P.home (P.order j (.inl i)) = j
  · rw [P.at_home s h,localVar,ite_eq_left h]
  rw [P.away s h,localVar,ite_eq_right h,entry_still,entry_null]

variable [Fintype D] [Fintype I] [Fintype L]

theorem restrict (ht : block s P.slot (z,P.fixed s) w = 0) (j : J) :
    s.plane (P.order j) z (P.data w j) = 0 := by
  apply Prod.ext
  · funext ⟨b,x,y⟩
    have h : (∑ d,entry (z d) (w.1 d) (P.fixed s d (P.row (j,b)))
        (w.2 d (P.row (j,b))) x y) = 0 :=
      congrFun (congrArg Prod.fst ht) (P.row (j,b),x,y)
    rw [← (P.order j).sum_comp,Fintype.sum_sum_type] at h
    refine Eq.trans ?_ h
    simp only [Frame.plane,LinearMap.coe_mk,AddHom.coe_mk,data,P.local_entry s]
    congr 1
    apply sum_congr rfl
    intro l _
    rw [P.away s (P.off j l),entry_null]
  exact funext (P.local_check s w.1 (fun d => congrFun (congrArg Prod.snd ht) d) j)

end Plan

end RankCompetition.TR05.Twin
