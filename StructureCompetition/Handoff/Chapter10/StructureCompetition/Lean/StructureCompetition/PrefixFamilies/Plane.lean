module

public import StructureCompetition.PrefixFamilies.Targets
public import StructureCompetition.PrefixFamilies.Root
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! PREFIX-CONTACT §7. On a plane the two missing coefficients are solved by the same two scalars. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

def planePoint (o v w : Parameters) (a b : ℝ) : Parameters :=
  ⟨o.u+a*v.u+b*w.u,o.v+a*v.v+b*w.v,o.w+a*v.w+b*w.w⟩

def independent (v w : Parameters) :=
  v.u*w.v ≠ v.v*w.u ∨ v.u*w.w ≠ v.w*w.u ∨ v.v*w.w ≠ v.w*w.v

def includesPlane (Θ : Set Parameters) :=
  ∃ o v w, independent v w ∧ ∀ a b, planePoint o v w a b ∈ Θ

def dot (v : Parameters) (p : ℝ[X]) :=
  v.u*p.coeff 4 + v.v*p.coeff 5 + v.w*p.coeff 6

def minor (v w : Parameters) (p q : ℝ[X]) := dot v p * dot w q - dot w p * dot v q

variable {v w o : Parameters} {P Q : ℝ[X]} {Θ : Set Parameters}

theorem missing_plane (o v w : Parameters) (a b : ℝ) (p : ℝ[X]) :
    missing (planePoint o v w a b) p = missing o p - a * dot v p - b * dot w p := by
  simp [missing,planePoint,dot]
  ring

theorem solve_plane (incl : ∀ a b, planePoint o v w a b ∈ Θ) (dp : P.natDegree ≤ 6)
    (dq : Q.natDegree ≤ 6) (nz : minor v w P Q ≠ 0) :
    ∃ θ ∈ Θ, P ∈ space θ ∧ Q ∈ space θ := by
  let a := (missing o P*dot w Q - missing o Q*dot w P)/minor v w P Q
  let b := (dot v P*missing o Q - dot v Q*missing o P)/minor v w P Q
  refine ⟨_,incl a b,(mem_space _).mpr ⟨dp,?_⟩,(mem_space _).mpr ⟨dq,?_⟩⟩
  all_goals
    rw [missing_plane]
    unfold a b
    field_simp
    unfold minor
    ring

theorem witness_plane (h : independent v w) :
    ∃ P Q : ℝ[X], P.Monic ∧ P.natDegree = 6 ∧ P.coeff 0 = 0 ∧
      Q.natDegree ≤ 6 ∧ minor v w P Q ≠ 0 := by
  have mon : (X^6 + X^4 : ℝ[X]).Monic :=
    (monic_X_pow 6).add_of_left (degree_lt_degree (by simp))
  have deg : (X^6 + X^4 : ℝ[X]).natDegree = 6 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  by_cases h₁ : v.u*w.w = v.w*w.u
  · by_cases h₂ : v.v*w.w = v.w*w.v
    · refine ⟨X^6+X^4,X^5,mon,deg,by simp,by simp,?_⟩
      simp [minor,dot,coeff_X_pow]
      intro e
      apply (h.resolve_right (not_or.mpr ⟨not_not.mpr h₁,not_not.mpr h₂⟩))
      linarith
    refine ⟨X^6,X^5,monic_X_pow _,by simp,by simp,by simp,?_⟩
    simp [minor,dot,coeff_X_pow]
    intro e
    exact h₂ (by linarith)
  refine ⟨X^6,X^4,monic_X_pow _,by simp,by simp,by simp,?_⟩
  simp [minor,dot,coeff_X_pow]
  intro e
  exact h₁ (by linarith)

theorem prepare_plane (h : P.Monic) (d : P.natDegree = 12) :
    ∃ n J : ℝ[X], n.Monic ∧ n.natDegree = 6 ∧ n.coeff 0 = 0 ∧
      J.natDegree ≤ 6 ∧ P = n^2 + J := by
  obtain ⟨u,hu⟩ := root_exists (s:=6) (by decide) h d
  let c := u.coeff 0
  have lo : (C c).natDegree < u.natDegree := by rw [hu.degree]; simp
  have deg : (u - C c).natDegree = 6 := (natDegree_sub_eq_left_of_natDegree_lt lo).trans hu.degree
  have top : (u - C c).coeff 6 = 1 := by
    have head : u.coeff 6 = 1 := by rw [← hu.degree,hu.monic.coeff_natDegree]
    simp [head]
  refine ⟨u-C c,P-(u-C c)^2,monic_of_natDegree_le_of_coeff_eq_one _ deg.le top,
    deg,by simp [c],?_,by ring⟩
  have ident : P-(u-C c)^2 = -(u^2-P) + C (2*c)*u - C (c^2) := by
    rw [map_mul,map_ofNat,map_pow]
    ring
  rw [ident]
  apply (natDegree_sub_le ..).trans
  refine max_le ((natDegree_add_le ..).trans (max_le ?_ ?_)) (by simp)
  · rw [natDegree_neg]
    exact hu.error.le
  exact (natDegree_C_mul_le ..).trans hu.degree.le

end
end StructureCompetition.PrefixFamilies
