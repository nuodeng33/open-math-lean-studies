module

public import RankCompetition.TR05.JetPlaneRelabel

/-!
The normalization corrections preserve the three-factor derivative and detect every remaining component.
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

open RankCompetition.TR05.Group.Block RankCompetition.TR05.Group.Growth
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Three
variable (T : Three S) (p : Full n) (G : T.Picks n I) (f : Fin r → I)
    (x : Fin r → Raw n S) (u : Fin r → TangentData p S)

theorem projected_zero (hu : assemble (reduced p) x u = 0) :
    block G f (T.order x) (T.corrected p G f x u) = 0 := by
  apply Prod.ext
  · funext ⟨c,a,b⟩
    have hh := congrFun hu (T.address p a b c)
    simp only [block,LinearMap.coe_mk,AddHom.coe_mk,total,corrected_cell,Prod.fst_zero,
      Pi.zero_apply]
    simpa only [assemble_apply,Finset.sum_apply,Pi.zero_apply] using hh
  funext i
  simp [block,Coordinates.pivots,corrected]

theorem corrected_kernel (hx : ∀ i, Nonvanishing (x i))
    (h : T.corrected p G f x u = 0) : u = 0 := by
  funext i
  let w := (liftData p (u i)).2
  have ho (s : S) : w s (p s) = 0 := by simp [w,liftData]
  have ha (a : Fin (n T.x)) : w T.x a = w T.x (G.x (f i)) := by
    have hh : x i T.x a * (w T.x a - w T.x (G.x (f i))) = 0 :=
      congrFun (congrArg Prod.fst (congrFun (congrArg Prod.fst h) i)) a
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hx _ _ _))
  have hb (b : Fin (n T.y)) : w T.y b = w T.y (G.y (f i)) := by
    have hh : x i T.y b * (w T.y b - w T.y (G.y (f i))) = 0 :=
      congrFun (congrArg Prod.snd (congrFun (congrArg Prod.fst h) i)) b
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hx _ _ _))
  have ha' := (ha (p T.x)).symm.trans (ho T.x)
  have hb' := (hb (p T.y)).symm.trans (ho T.y)
  have hc (c : Fin (n T.z)) : (u i).1 + w T.z c = 0 := by
    have hh : x i T.z c * ((u i).1 + w T.z c + w T.x (G.x (f i)) + w T.y (G.y (f i))) = 0 :=
      congrFun (congrFun (congrArg Prod.snd h) i) c
    simpa only [ha',hb',add_zero] using (mul_eq_zero.mp hh).resolve_left (hx _ _ _)
  have h₀ : (u i).1 = 0 := by simpa only [ho,add_zero] using hc (p T.z)
  have hall (s : S) (a : Fin (n s)) : w s a = 0 := by
    have hmem : s ∈ ({T.x,T.y,T.z} : Finset S) := T.all ▸ mem_univ s
    simp only [mem_insert,mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (ha _).trans ha'
    · exact (hb _).trans hb'
    simpa only [h₀,zero_add] using hc a
  refine Prod.ext h₀ ?_
  funext ⟨s,j,hj⟩
  simpa only [w,liftData,dite_eq_right hj,Prod.snd_zero,Pi.zero_apply] using hall s j

theorem reduced_inj (hx : ∀ i, Nonvanishing (x i))
    (hi : Function.Injective (block G f (T.order x))) :
    Function.Injective (assemble (reduced p) x) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  exact T.corrected_kernel p G f x z hx (hi ((T.projected_zero p G f x z hz).trans (map_zero _).symm))

end Three

end Plane

end RankCompetition.TR05.Jet
