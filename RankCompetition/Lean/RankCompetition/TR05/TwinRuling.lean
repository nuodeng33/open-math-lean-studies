module

public import RankCompetition.TR05.TwinTile
public import RankCompetition.TR05.TwinFrame

/-!
Two adjacent unused entries are one point of the residual Segre
and one tangent at that exact point. Thus the external data obey
all the constraints imposed by the collision.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

def along (p q : A × B) : Node A B :=
  if p.1 = q.1 then ((spike p.1,0),(spike p.2,spike q.2))
  else ((spike p.1,spike q.1),(spike p.2,0))

theorem spike_prod (p : A × B) (x : A) (y : B) :
    spike p.1 x * spike p.2 y = spike p (x,y) := by
  simp only [spike,Prod.ext_iff]
  split_ifs <;> simp_all

theorem radial_along {p q : A × B} (h : Touch p q) (x : A) (y : B) (u : Coeff) :
    radial (along p q) u x y = u.1 * spike p (x,y) + u.2 * spike q (x,y) := by
  rw [← spike_prod,← spike_prod]
  by_cases he : p.1 = q.1
  · simp [radial,base,edge,along,he]
  have hx := h.resolve_left he
  simp [radial,base,edge,along,he,hx]

namespace Tile
variable {S : Finset (A × B)} (e : Tile L S)

def data (l : L) := along (e.atCell l false) (e.atCell l true)

theorem off {x : A} {y : B} (h : (x,y) ∉ S) (l : L) (u : Coeff) :
    radial (e.data l) u x y = 0 := by
  have hn (b) : (x,y) ≠ e.atCell l b := fun hq => h (hq.symm ▸ e.mem l b)
  simp only [data,radial_along (e.touch l),spike_away (hn _),mul_zero,add_zero]

theorem unique (l j : L) (b : Bool) (u : Coeff) :
    radial (e.data l) u (e.atCell j b).1 (e.atCell j b).2 =
      if l = j then (if b then u.2 else u.1) else 0 := by
  rw [data,radial_along (e.touch l),Prod.mk.eta]
  by_cases he : l = j
  · subst j
    have hn : e.atCell l false ≠ e.atCell l true :=
      fun h => Bool.false_ne_true (e.sep _ _ _ _ h).2
    cases b
    · simp [spike_away hn]
    simp [spike_away (Ne.symm hn)]
  have hn (c) : e.atCell j b ≠ e.atCell l c := fun h => he (e.sep _ _ _ _ h).1.symm
  simp [he,spike_away (hn _)]

theorem recover [Fintype L] (u : L → Coeff)
    (h : ∀ x y, ∑ l, radial (e.data l) (u l) x y = 0) : u = 0 := by
  funext j
  have hz (b) := h (e.atCell j b).1 (e.atCell j b).2
  simp_rw [e.unique] at hz
  exact Prod.ext (by simpa using hz false) (by simpa using hz true)

end Tile

end RankCompetition.TR05.Twin
