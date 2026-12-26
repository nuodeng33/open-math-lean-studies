module

public import RankCompetition.TR05.TwinRestrict

/-!
A coefficient row outside the chosen planes is also tested, by
making two copies of its equation and setting angular motion to zero.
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

variable [Fintype D] [Fintype I] [Fintype L] (z : D → Node A B)

theorem radial_row (hi : ∀ j, Function.Injective (s.plane (P.order j) z))
    (u : D → Coeff) (hu : ∀ x y, ∑ d, radial (z d) (u d) x y = 0) (d : D) :
    u d = 0 := by
  let j := P.home d
  let t : PlaneData A B I L :=
    (0,fun i _ => u (P.order j (.inl i)),fun l _ => u (P.order j (.inr l)))
  have h : s.plane (P.order j) z t = 0 := by
    apply Prod.ext
    · funext ⟨b,x,y⟩
      have hh := hu x y
      rw [← (P.order j).sum_comp,Fintype.sum_sum_type] at hh
      simpa only [Frame.plane,LinearMap.coe_mk,AddHom.coe_mk,t,Pi.zero_apply,
        entry_still,Prod.fst_zero] using hh
    funext i
    simp [Frame.plane,t,Frame.gauge,check]
  have ht := hi j (h.trans (map_zero _).symm)
  have hm : u (P.order (P.home d) (.inl (P.slot d))) = 0 :=
    congrFun (congrFun (congrArg (fun v => v.2.1) ht) (P.slot d)) false
  rwa [P.here] at hm

theorem combine (hi : ∀ j, Function.Injective (s.plane (P.order j) z)) :
    Function.Injective (block s P.slot (z,P.fixed s)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have hw₁ : w.1 = 0 := by
    funext d
    have he := P.restrict s z w hw (P.home d)
    have hg := hi (P.home d) (he.trans (map_zero _).symm)
    have hh : P.localVar w.1 (P.home d) (P.slot d) = 0 :=
      congrFun (congrArg Prod.fst hg) (P.slot d)
    rwa [P.at_slot] at hh
  refine Prod.ext hw₁ ?_
  funext d c
  refine P.radial_row s z hi (fun v => w.2 v c) ?_ d
  intro x y
  have hc : (∑ i,entry (z i) (w.1 i) (P.fixed s i c) (w.2 i c) x y) = 0 :=
    congrFun (congrArg Prod.fst hw) (c,x,y)
  simpa only [hw₁,Pi.zero_apply,entry_still] using hc

variable [Fintype A] [Fintype B] [Fintype C] [Fintype J] [Nonempty B]

include P in
theorem generic_block (h : 2 * Fintype.card L +
    Fintype.card I * (Fintype.card A + Fintype.card B) ≤
    Fintype.card A * Fintype.card B) :
    General (fun v : ArrayData A B C D => Function.Injective (block s P.slot v)) := by
  obtain ⟨x,hx⟩ := (General.all univ (P:=fun j v => Function.Injective (s.plane (P.order j) v))
    (fun j _ => s.general _ h)).some
  exact general_injective _ (block_poly _ _) (P.combine s x (fun j => hx j (mem_univ _)))

end Plan

end RankCompetition.TR05.Twin
