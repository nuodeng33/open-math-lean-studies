module

public import RankCompetition.TR05.JetPowerPath

/-!
Exact formulas for the projected value and derivative coefficients along a path using several rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {J Q : Type} [DecidableEq J] {m : ℕ}
    (a : J) (c : Fin m → J) (x : ℝ) (P : Q → ℝ[X])

def contrast (a u : J) (v : Q → ℝ) : J → Q → ℝ := Pi.single u v - Pi.single a v

def expansion (j : ℕ) : J → Q → ℝ :=
  Pi.single a (term P j) + ∑ i ∈ univ.filter (fun i : Fin m => i.val ≤ j),
    (x^i.val) • contrast a (c i) (term P (j-i.val))

theorem row_value (b : J) (v : Q → ℝ) (q : Q) :
    (Pi.single a v : J → Q → ℝ) b q = flagVal a b * v q := by
  rw [Pi.single_apply,flagVal]
  split <;> simp

theorem contrast_apply (a u : J) (v : Q → ℝ) (b : J) (q : Q) :
    contrast a u v b q = (flagVal u b - flagVal a b) * v q := by
  simp only [contrast,Pi.sub_apply,row_value,sub_mul]

theorem expansion_eq (j : ℕ) (b : J) :
    term (fun z => rowPoly a c x b * P z) j = expansion a c x P j b := by
  funext z
  simp only [term,rowPoly,add_mul,Finset.sum_mul,coeff_add,finsetSum_coeff,coeff_C_mul,
    expansion,Pi.add_apply,Finset.sum_apply,
    row_value,sum_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,coeff_C_mul,mul_comm (X^i.val),coeff_mul_X_pow']
  split
  · rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,contrast_apply,term]
    ring
  simp

section
variable {K H R : Type} {E : Chart H R} {A : Chart K Q}
  (s : Band.Split E A J) [Fintype K] [Fintype H] [Fintype Q] [Fintype R]
  [DecidableEq K] [DecidableEq H] (p : K → ℝ[X])

omit [Fintype H] [Fintype Q] [DecidableEq H] [DecidableEq K] in
theorem assigned_values (j : ℕ) :
    routes s (term (basePoly E.mask (powerPath s a c x p)) j) =
      expansion a c x (basePoly A.mask p) j := by
  funext b
  rw [← expansion_eq]
  apply terms_transport (s.proj b)
  intro t
  rw [ev_base,s.factor,path_tone,path_tail]
  funext z
  rw [Pi.smul_apply,← ev_base]
  simp [ev]

theorem assigned_partials (k : K) (j : ℕ) :
    routes s (term (diffPoly E (powerPath s a c x p) (s.place (Pi.single k 1))) j) =
      expansion a c x (anglePoly A.mask p k) j := by
  funext b
  rw [← expansion_eq]
  apply terms_transport (s.proj b)
  intro t
  rw [ev_diff,s.first,s.clear,zero_smul,zero_add,s.place_tail,path_tail,path_tone,
    ← diff_single A p k]
  funext z
  rw [Pi.smul_apply,← ev_diff]
  simp [ev]

omit [DecidableEq K] in
theorem assigned_change (u : J) (j : ℕ) :
    routes s (term (diffPoly E (powerPath s a c x p) (turnDir s a u)) j) =
      contrast a u (term (basePoly A.mask p) j) := by
  funext b
  let g z := C (flagVal u b - flagVal a b) * basePoly A.mask p z
  have he : term g j = contrast a u (term (basePoly A.mask p) j) b := by
    funext z
    rw [contrast_apply]
    simp only [g,term,coeff_C_mul]
  rw [← he]
  apply terms_transport (s.proj b)
  intro t
  have h₀ : s.tail (turnDir s a u) = 0 := by simp [turnDir,s.paint_tail]
  rw [ev_diff,s.first,h₀,map_zero,smul_zero,add_zero,difference,path_tail,← ev_base]
  funext z
  simp [g,ev]

end

end RankCompetition.TR05.Jet
