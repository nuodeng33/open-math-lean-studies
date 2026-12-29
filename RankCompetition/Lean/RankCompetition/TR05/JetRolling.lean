module

public import RankCompetition.TR05.JetFlatLine
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
Translate a vector polynomial and differentiate its coefficient columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Confluence Polynomial
variable {Q : Type} (F : Q → ℝ[X])

def rolling (t : ℝ) (j : ℕ) := term (fun q => taylor t (F q)) j

theorem rolling_zero : rolling F 0 = term F := by
  funext j q; simp [rolling,term]

theorem rolling_eval (t : ℝ) (q : Q) : rolling F t 0 q = (F q).eval t :=
  taylor_coeff_zero _ _

theorem rolling_poly [Fintype Q] (j : ℕ) : PMap (fun t => rolling F t j) := by
  apply poly_pi
  intro q
  simp only [rolling,term,taylor_coeff]
  suffices ∀ f : ℝ[X], IsPoly (fun t => f.eval t) from this _
  intro f
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n r =>
    simp only [eval_monomial]
    exact (IsPoly.const r).mul ((IsPoly.linear (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).pow n)

theorem rolling_deriv [Fintype Q] (x : ℝ) (j : ℕ) :
    HasDerivAt (fun t => rolling F t j) (((j:ℝ)+1) • rolling F x (j+1)) x := by
  apply hasDerivAt_pi.mpr
  intro q
  simp only [rolling,term,taylor_coeff,Pi.smul_apply]
  have he : derivative (hasseDeriv j (F q)) = (j+1) • hasseDeriv (j+1) (F q) := by
    have hh := LinearMap.congr_fun (hasseDeriv_comp (R:=ℝ) 1 j) (F q)
    simpa only [LinearMap.comp_apply,hasseDeriv_one',Nat.add_comm 1 j,
      LinearMap.smul_apply,Nat.choose_one_right] using hh
  have h := (hasseDeriv j (F q)).hasDerivAt x
  rw [he,eval_smul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_add,Nat.cast_one] at h
  exact h

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
   (T : D →ₗ[ℝ] (Q → ℝ)) (k : ℕ)

def slide (t : ℝ) := adjoin T (range k) (rolling F t)

theorem slide_poly [Fintype Q] (a : D × (↥(range k) → ℝ)) :
    PMap (fun t => slide F T k t a) := by
  change PMap (fun t => T a.1 + ∑ j : ↥(range k), a.2 j • rolling F t j)
  exact (PMap.const _).add (PMap.sum _ (z:=fun j : ↥(range k) =>
    fun t => a.2 j • rolling F t j) fun j _ =>
      PMap.smul (.const _) (rolling_poly F j))

theorem slide_mem (t : ℝ) {j : ℕ} (h : j < k) : rolling F t j ∈ (slide F T k t).range := by
  refine ⟨(0,fun i => if i.val = j then 1 else 0),?_⟩
  unfold slide
  rw [adjoin_apply T (range k) (rolling F t) 0 (fun i => if i = j then 1 else 0)]
  simp [h,ite_smul]

end RankCompetition.TR05.Jet
