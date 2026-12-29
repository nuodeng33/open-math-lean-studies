module

public import RankCompetition.TR05.JetTransport
public import RankCompetition.TR05.BandFrame

/-!
A constant coordinate of the new factor puts a whole polynomial path into one chosen row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q H R J : Type} {E : Chart H R} {A : Chart K Q}
    (s : Band.Split E A J)

def fill : (K → ℝ) →ₗ[ℝ] (H → ℝ) where
  toFun := s.place
  map_add' x y := by
    apply sub_eq_zero.mp
    exact s.zero _ (by intro b; simp [s.clear]) (by simp [s.place_tail])
  map_smul' t x := by
    apply sub_eq_zero.mp
    exact s.zero _ (by intro b; simp [s.clear]) (by simp [s.place_tail])

variable [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    [Fintype Q] [Fintype R] [DecidableEq J]

def paintPoly (a : J) (p : K → ℝ[X]) (h : H) :=
  C (s.paint a 0 h) + transport (fill s) p h

omit [DecidableEq K] [Fintype H] [DecidableEq H] [Fintype Q] [Fintype R] [DecidableEq J] in
theorem ev_paint (a : J) (p : K → ℝ[X]) (t : ℝ) :
    ev (paintPoly s a p) t = s.paint a 0 + (1:ℝ) • s.place (ev p t) := by
  rw [← show fill s (ev p t) = s.place (ev p t) from rfl,← ev_transport]
  funext i
  simp [paintPoly,ev]

omit [DecidableEq K] [Fintype H] [DecidableEq H] [Fintype Q] [Fintype R] [DecidableEq J] in
theorem ev_rest (a : J) (p : K → ℝ[X]) (t : ℝ) :
    s.tail (ev (paintPoly s a p) t) = ev p t := by
  simp [ev_paint,s.paint_tail,s.place_tail]

omit [DecidableEq K] [Fintype H] [DecidableEq H] [Fintype Q] [Fintype R] in
theorem ev_tone (a b : J) (p : K → ℝ[X]) (t : ℝ) :
    s.tone b (ev (paintPoly s a p) t) = if b = a then 1 else 0 := by
  rw [ev_paint,s.affine,s.clear,one_mul,add_zero]
  rw [s.color]; split <;> simp_all

def routes := LinearMap.pi s.proj

omit [Fintype K] [Fintype H] [Fintype Q] [DecidableEq K] [DecidableEq H] in
theorem color_read (a : J) {F : R → ℝ[X]} {G : Q → ℝ[X]}
    (he : ∀ c t, s.proj c (ev F t) = if c = a then ev G t else 0) (j : ℕ) :
    routes s (term F j) = Pi.single a (term G j) := by
  funext c
  rw [Pi.single_apply]
  by_cases h : c = a
  · rw [ite_eq_left h]
    exact terms_transport (s.proj c) (fun t => (he c t).trans (ite_eq_left h)) j
  rw [ite_eq_right h]
  have hh := terms_transport (s.proj c) (f:=F) (g:=fun _ => 0) (by
    intro t
    rw [he,ite_eq_right h]
    funext q; simp [ev]) j
  exact hh.trans (by funext q; simp [term])

omit [DecidableEq K] [Fintype H] [DecidableEq H] [Fintype Q] in
theorem color_value (a : J) (p : K → ℝ[X]) (j : ℕ) :
    routes s (term (basePoly E.mask (paintPoly s a p)) j) =
      Pi.single a (term (basePoly A.mask p) j) := by
  apply color_read
  intro c t
  rw [ev_base,s.factor,ev_tone,ev_rest,ev_base]
  split <;> simp_all

end RankCompetition.TR05.Jet
