module

public import RankCompetition.TR05.JetPaint

/-!
Recover each angular coefficient at home and each radial coefficient in every other row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q H R J : Type} {E : Chart H R} {A : Chart K Q}
    (s : Band.Split E A J) [Fintype K] [Fintype H] [Fintype Q] [Fintype R]
    [DecidableEq J] [DecidableEq K] [DecidableEq H]

theorem color_angular (a : J) (p : K → ℝ[X]) (k : K) (j : ℕ) :
    routes s (term (diffPoly E (paintPoly s a p) (s.place (Pi.single k 1))) j) =
      Pi.single a (term (anglePoly A.mask p k) j) := by
  apply color_read
  intro c t
  rw [ev_diff,s.first,s.clear,zero_smul,zero_add,s.place_tail,ev_rest,ev_tone,
    ← diff_single A p k,ev_diff]
  split <;> simp_all

def turnDir (a b : J) := s.paint b 0 - s.paint a 0

omit [Fintype K] [Fintype H] [Fintype Q] [Fintype R] [DecidableEq K] [DecidableEq H] in
theorem turn_rate (a b c : J) :
    s.tone c (s.paint a 0) + s.rate c (turnDir s a b) = if c = b then 1 else 0 := by
  have he := s.affine c (s.paint a 0) (turnDir s a b) 1
  rw [one_smul,turnDir,add_sub_cancel,one_mul,s.color] at he
  rw [turnDir,← he]; split <;> simp_all

omit [DecidableEq K] in
theorem color_neighbor (a b : J) (p : K → ℝ[X]) (j : ℕ) :
    routes s (term (basePoly E.mask (paintPoly s a p)) j +
      term (diffPoly E (paintPoly s a p) (turnDir s a b)) j) =
      Pi.single b (term (basePoly A.mask p) j) := by
  let f := basePoly E.mask (paintPoly s a p)
  let g := diffPoly E (paintPoly s a p) (turnDir s a b)
  have ht : term f j + term g j = term (f+g) j := by
    funext q; simp [term]
  rw [ht]
  apply color_read
  intro c t
  have e : ev (f+g) t = ev f t + ev g t := by funext q; simp [ev]
  have h₀ : s.tail (turnDir s a b) = 0 := by simp [turnDir,s.paint_tail]
  have h₁ : s.tone c (ev (paintPoly s a p) t) = s.tone c (s.paint a 0) := by
    rw [ev_paint,s.affine,s.clear,mul_zero,add_zero]
  rw [e,map_add,ev_base,ev_diff,s.factor,s.first,h₀,map_zero,smul_zero,add_zero,
    h₁,ev_rest,← add_smul,turn_rate,ev_base]
  split <;> simp_all

end RankCompetition.TR05.Jet
