module

public import RankCompetition.TR05.JetPlaneSchedule

/-!
All local two-row tests are simultaneous. The same specialization detects every unused coefficient row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group
variable {A B C I L J D : Type}

open RankCompetition.TR05.Twin (Plan)
namespace Schedule
variable (G : Coordinates A B I) (P : Plan C D J I L)
    [Fintype D] [Fintype I] [Fintype L] (z : D → Point A B)

def localTest (w : Positions A B C D) (j : J) : Motion A B I L :=
  (active P w.1 j,fun i k => w.2 (P.order j (.inl i)) (P.row (j,k)),
    fun l k => w.2 (P.order j (.inr l)) (P.row (j,k)))

theorem restrict (w : Positions A B C D) (hw : block G P.slot (z,pin G P) w = 0)
    (j : J) : G.test (P.order j) z (localTest P w j) = 0 := by
  apply Prod.ext
  · funext ⟨k,a,b⟩
    have he : total (z,pin G P) w (P.row (j,k)) a b = 0 :=
      congrFun (congrArg Prod.fst hw) (P.row (j,k),a,b)
    rw [total,← (P.order j).sum_comp,Fintype.sum_sum_type] at he
    simp only [agree,other G P (P.off j _),show ∀ (l : L),
        cell (z (P.order j (.inr l))) (w.1 (P.order j (.inr l))) 0
          (w.2 (P.order j (.inr l)) (P.row (j,k))) a b =
            w.2 (P.order j (.inr l)) (P.row (j,k)) * value (z (P.order j (.inr l))) a b
      from fun _ => by simp [cell]] at he
    exact he
  exact funext fun i => active_gauge G P w.1 (fun d => congrFun (congrArg Prod.snd hw) d) j i

theorem radial_test (hi : ∀ j, Function.Injective (G.test (P.order j) z))
    (u : D → ℝ) (hu : ∀ a b, ∑ d, u d * value (z d) a b = 0) (d : D) :
    u d = 0 := by
  let j := P.home d
  let t : Motion A B I L :=
    (0,fun i _ => u (P.order j (.inl i)),fun l _ => u (P.order j (.inr l)))
  have he : G.test (P.order j) z t = 0 := by
    apply Prod.ext
    · funext ⟨k,a,b⟩
      have h := hu a b
      rw [← (P.order j).sum_comp,Fintype.sum_sum_type] at h
      simpa [Coordinates.test,t,cell,change] using h
    rfl
  have ht := hi j (he.trans (map_zero _).symm)
  have hm : u (P.order (P.home d) (.inl (P.slot d))) = 0 :=
    congrFun (congrFun (congrArg (fun v => v.2.1) ht) (P.slot d)) false
  rwa [P.here] at hm

theorem combined (hi : ∀ j, Function.Injective (G.test (P.order j) z)) :
    Function.Injective (block G P.slot (z,pin G P)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have hv : w.1 = 0 := by
    funext d
    have ht := restrict G P z w hw (P.home d)
    have he := hi (P.home d) (ht.trans (map_zero _).symm)
    have hh : active P w.1 (P.home d) (P.slot d) = 0 :=
      congrFun (congrArg Prod.fst he) (P.slot d)
    rwa [active_here] at hh
  refine Prod.ext hv ?_
  funext d c
  refine radial_test G P z hi (fun i => w.2 i c) ?_ d
  intro a b
  have hh : total (z,pin G P) w c a b = 0 := congrFun (congrArg Prod.fst hw) (c,a,b)
  simpa [total,hv,cell,change] using hh

theorem generic_block [Fintype A] [Fintype B] [Fintype C] [Fintype J] {W : Type}
    (e : W × Bool ↪ I) (g : L ↪ G.Avail W) :
    General (fun v : Positions A B C D => Function.Injective (block G P.slot v)) := by
  obtain ⟨v,hv⟩ := (General.all univ (P:=fun j v => Function.Injective (G.test (P.order j) v))
    (fun j _ => G.general _ e g)).some
  exact general_injective _ (block_poly _ _) (combined G P v (fun j => hv j (mem_univ _)))

end Schedule

end Plane

end RankCompetition.TR05.Jet
