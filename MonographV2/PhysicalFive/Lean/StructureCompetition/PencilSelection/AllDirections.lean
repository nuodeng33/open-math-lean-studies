module

public import StructureCompetition.PencilSelection.ParallelOpen

/-!
# An exact pair for every real projective direction

PENCIL-SELECTION.md (1), under the two finite root tests and the
parallel inequalities. No analytic selection or common bound on
the separation threshold enters this result.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Chart} {P : Prefix} {F G : ℝ[X]}

theorem GoodInfinity.all_large (h : GoodInfinity D P) (hh : P.h ≠ 0)
    (hr : Realizes P F G D) :
    ∀ᶠ r : ℝ in atTop, 0 < r ∧ ∃ m : ℝ, ∃ d ∈ P.D,
      mark P (F+d) G (m+r) ∧ mark P (F+d) G (m-r) := by
  have hs := h.solve hh (U := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  filter_upwards [hi.eventually hs,eventually_gt_atTop (0:ℝ)] with r ht hp
  obtain ⟨m,he,hg,_⟩ := ht
  refine ⟨hp,m,?_⟩
  simpa only [one_div,inv_inv] using hg.complete he (inv_ne_zero hp.ne') hh hr

theorem GoodInfinity.preserve (h : GoodInfinity D P) (hh : P.h ≠ 0)
    (hr : Realizes P F G D) : keepsLower P F G := by
  intro R
  obtain ⟨r,⟨hp,m,d,hd,ha,hb⟩,he⟩ :=
    ((h.all_large hh hr).and (eventually_gt_atTop R)).exists
  exact ⟨d,hd,m+r,m-r,by linarith,
    (show R < m+r-(m-r) by linarith).trans_le (le_abs_self _),ha,hb⟩

theorem projective_selection {a b : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hb : GoodRoot D P b) (hne : a ≠ b)
    (hi : GoodInfinity D P) (hr : Realizes P F G D)
    {v : ℝ[X]} (hv : v ∈ P.V) (b₀ : ℝ) :
    selects P (F+C b₀*G+v) G :=
  directions_of_roots hh ha hb hne hr (hi.preserve hh hr) hv b₀

theorem all_real_directions {a b : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hb : GoodRoot D P b) (hne : a ≠ b)
    (hi : GoodInfinity D P) (hr : Realizes P F G D) : selects P F G := by
  simpa using projective_selection hh ha hb hne hi hr P.V.zero_mem 0

theorem preserving_the_pencil {a b : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hb : GoodRoot D P b) (hne : a ≠ b)
    (hi : GoodInfinity D P) (hr : Realizes P F G D)
    {v : ℝ[X]} (hv : v ∈ P.V) (b₀ : ℝ) (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) (R : ℝ) :
    let F₀ := F+C b₀*G+v
    ∃ d ∈ P.D, ∃ e ∈ P.D, C x*d+C y*e = 0 ∧
      (∀ n : ℕ, 7 ≤ n → (F₀+d).coeff n = F₀.coeff n ∧ (G+e).coeff n = G.coeff n) ∧
      separated P (F₀+d) (G+e) R ∧ Program initial 6 (P.plane (F₀+d) (G+e)) ∧
      C x*F₀+C y*G ∈ P.plane (F₀+d) (G+e) := by
  intro F₀
  have h := projective_selection hh ha hb hne hi hr hv b₀
  obtain ⟨d,hd,e,he,hz,hs⟩ := h x y hxy R
  refine ⟨d,hd,e,he,hz,fun _ hn => ⟨high_preserved P hd F₀ hn,high_preserved P he G hn⟩,
    hs,compose_program (program_V P) (program_separated P hs),?_⟩
  refine (mem_plane P).mpr ⟨x,y,0,P.V.zero_mem,?_⟩
  rw [zero_add,mul_add,mul_add (C y),add_add_add_comm,hz,add_zero]

end
end StructureCompetition.PencilSelection
