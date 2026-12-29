module

public import RankCompetition.TR05.JetPlaneCombine
public import RankCompetition.TR05.GrowthNormalized

/-!
Read any three spatial factors in a chosen order and recenter their logarithmic variations at the prescribed coordinates.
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

structure Three (S : Finset (Fin d)) where
  x : S
  y : S
  z : S
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  all : (univ : Finset S) = {x,y,z}

theorem choose_three (hs : S.card = 3) : Nonempty (Three S) := by
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp
    (show (univ : Finset S).card = 3 by simp [hs])
  exact ⟨⟨x,y,z,hxy,hxz,hyz,he⟩⟩

namespace Three
variable (T : Three S)

abbrev Data3 (n : Fin d → ℕ) (r : ℕ) :=
  Positions (Fin (n T.x)) (Fin (n T.y)) (Fin (n T.z)) (Fin r)

abbrev Picks (n : Fin d → ℕ) (I : Type) :=
  Coordinates (Fin (n T.x)) (Fin (n T.y)) I

def order : (Fin r → Raw n S) →ₗ[ℝ] T.Data3 n r :=
  ⟨⟨fun a => (fun i => (a i T.x,a i T.y),fun i => a i T.z),fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem order_onto : Function.Surjective (T.order (r:=r) (n:=n)) := by
  intro v
  let g i : Raw n S := Function.update (Function.update (Function.update
    (0:Raw n S) T.x (v.1 i).1) T.y (v.1 i).2) T.z (v.2 i)
  exact ⟨g,Prod.ext (funext fun i => Prod.ext
    (by simp [order,g,T.xy,T.xz]) (by simp [order,g,T.yz]))
    (by funext i;simp [order,g])⟩

def address (p : Full n) (a : Fin (n T.x)) (b : Fin (n T.y)) (c : Fin (n T.z)) :
    Cell n S :=
  Function.update (Function.update (Function.update (origin p S) T.x a) T.y b) T.z c

variable (p : Full n) (G : T.Picks n I) (f : Fin r → I)
   (x : Fin r → Raw n S) (u : Fin r → TangentData p S)

def corrected : T.Data3 n r :=
  let R := fun i => (liftData p (u i)).2
  let a := fun i => R i T.x (G.x (f i))
  let b := fun i => R i T.y (G.y (f i))
  (fun i => (fun j => x i T.x j * (R i T.x j - a i),
             fun j => x i T.y j * (R i T.y j - b i)),
   fun i j => x i T.z j * ((u i).1 + R i T.z j + a i + b i))

theorem corrected_cell (i : Fin r) (a : Fin (n T.x)) (b : Fin (n T.y)) (c : Fin (n T.z)) :
    cell ((T.order x).1 i) ((T.corrected p G f x u).1 i) ((T.order x).2 i c)
      ((T.corrected p G f x u).2 i c) a b =
       reduced p (x i) (u i) (T.address p a b c) := by
  change _ = law (x i) (liftData p (u i)) (T.address p a b c)
  simp only [law,prodCell,T.all,prod_insert,prod_singleton,sum_insert,sum_singleton,
    mem_insert,mem_singleton,T.xy,T.xz,T.yz,not_false_eq_true,or_self,
    LinearMap.coe_mk,AddHom.coe_mk]
  simp only [address,Function.update_of_ne T.xy,Function.update_of_ne T.xz,
    Function.update_of_ne T.yz,Function.update_self,order,corrected,cell,value,change,
    LinearMap.coe_mk,AddHom.coe_mk]
  change _ = _ * ((u i).1 + _)
  ring

end Three

end Plane

end RankCompetition.TR05.Jet
