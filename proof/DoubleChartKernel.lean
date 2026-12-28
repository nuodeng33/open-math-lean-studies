module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Polynomial Filter
open scoped Topology
namespace MF25.DoubleOrbit.Chart

inductive Term (n : ℕ)
| lit (a : ℤ) | x | param (i : Fin n)
| add (p q : Term n) | mul (p q : Term n) | pow (p : Term n) (k : ℕ)
deriving Inhabited
variable {n : ℕ}
instance : Add (Term n) := ⟨Term.add⟩
instance : Mul (Term n) := ⟨Term.mul⟩
instance (k : ℕ) : OfNat (Term n) k := ⟨Term.lit k⟩
instance : HPow (Term n) ℕ (Term n) := ⟨Term.pow⟩
instance : Neg (Term n) := ⟨fun t => Term.mul (.lit (-1)) t⟩
instance : Sub (Term n) := ⟨fun a b => a + -b⟩
def Term.ev {R : Type*} [CommRing R] (x : R) (z : Fin n → R) : Term n → R
  | .lit c => c | .x => x | .param i => z i
  | .add a b => a.ev x z + b.ev x z | .mul a b => a.ev x z * b.ev x z
  | .pow a k => (a.ev x z)^k

def Term.du {R : Type*} [CommRing R] (x : R) (w : Fin n → R) : Term n → R
  | .lit _ => 0 | .x => 0 | .param i => w i
  | .add a b => a.du x w + b.du x w
  | .mul a b => a.du x w * b.ev x 0 + a.ev x 0 * b.du x w
  | .pow a k => k * (a.ev x 0)^(k-1) * a.du x w

theorem Term.ev_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (e : Term n) (x : R) (z : Fin n → R) :
    h (e.ev x z) = e.ev (h x) (fun i => h (z i)) := by
  induction e <;> simp_all [Term.ev]

theorem Term.du_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (e : Term n) (x : R) (w : Fin n → R) :
    h (e.du x w) = e.du (h x) (fun i => h (w i)) := by
  induction e <;> simp_all [Term.du,Term.ev_map] <;> rfl

theorem Term.analytic (e : Term n) (x : ℝ) : AnalyticAt ℝ (e.ev x) 0 := by
  induction e with
  | lit => exact analyticAt_const
  | x => exact analyticAt_const
  | param i => exact (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | pow a k h => exact h.pow _

theorem Term.slope (e : Term n) (x : ℝ) (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => e.ev x (t • v)) (e.du x v) 0 := by
  induction e with
  | lit => exact hasDerivAt_const _ _
  | x => exact hasDerivAt_const _ _
  | param i => simpa [Term.ev,Term.du] using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
  | add a b ha hb => exact ha.fun_add hb
  | mul a b ha hb => simpa only [Term.du,Term.ev,zero_smul] using ha.fun_mul hb
  | pow a k ha => simpa only [Term.du,Term.ev,zero_smul,Pi.pow_def] using ha.pow k

abbrev V (n : ℕ) := Fin n → ℝ
def chart (e : Term n) (z : V n) (i : Fin n) := e.ev (i.val:ℝ) z
def Jac (R : Type*) [CommRing R] (e : Term n) : Matrix (Fin n) (Fin n) R :=
  fun i j => e.du (i.val:R) (Pi.single j 1)

theorem jac_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (e : Term n) :
    h.mapMatrix (Jac R e) = Jac S e := by
  ext i j
  change h (e.du (i.val:R) (Pi.single j 1)) = _
  rw [Term.du_map,map_natCast]
  congr 1
  funext k
  by_cases hk : k = j <;> simp [hk]

theorem chart_differential (e : Term n) (w : V n) :
    fderiv ℝ (chart e) 0 w = (Jac ℝ e).mulVec w := by
  let D := fderiv ℝ (chart e) 0
  have ha : AnalyticAt ℝ (chart e) 0 := analyticAt_pi_iff.mpr fun i => e.analytic _
  have slope (v : V n) : HasDerivAt (fun t : ℝ => chart e (t • v)) (D v) 0 := by
    have h : HasFDerivAt (chart e) D ((0:ℝ) • v) := by rw [zero_smul];exact ha.differentiableAt.hasFDerivAt
    have line : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    exact h.comp_hasDerivAt (f:=fun t : ℝ => t • v) 0 line
  have col (j i : Fin n) : D (Pi.single j 1) i = Jac ℝ e i j :=
    (hasDerivAt_pi.mp (slope (Pi.single j 1)) i).unique (e.slope _ _)
  have split : w = ∑ j, w j • Pi.single j (1:ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change D w = _
  rw [congrArg D split, map_sum]
  ext i
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col,Matrix.mulVec,dotProduct,mul_comm]

theorem image_nhds (e : Term n) {p : ℕ} [NeZero p] (R : Matrix (Fin n) (Fin n) (ZMod p))
    (hp : (0 : ZMod p) ≠ 1) (h : Jac (ZMod p) e * R = 1)
    {T : Set (V n)} (hT : T ∈ 𝓝 0) : chart e '' T ∈ 𝓝 (chart e 0) := by
  have hn : (Jac ℤ e).det ≠ 0 := by
    intro hz
    have ez := congrArg Matrix.det h
    rw [Matrix.det_mul,←jac_map (Int.castRingHom (ZMod p)),←RingHom.map_det,hz,map_zero,zero_mul,
      Matrix.det_one] at ez
    exact hp ez
  have hr : (Jac ℝ e).det ≠ 0 := by
    rw [←jac_map (Int.castRingHom ℝ),←RingHom.map_det]
    exact Int.cast_ne_zero.mpr hn
  have sur := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Jac ℝ e).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hr))
  have hs : Function.Surjective (fderiv ℝ (chart e) 0) := by
    intro y; obtain ⟨w,hw⟩ := sur y; exact ⟨w,(chart_differential e w).trans hw⟩
  have ha : AnalyticAt ℝ (chart e) 0 := analyticAt_pi_iff.mpr fun i => e.analytic _
  rw [←ha.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)]
  exact Filter.mem_map.mpr (Filter.mem_of_superset hT (Set.subset_preimage_image _ _))

#print axioms image_nhds
end MF25.DoubleOrbit.Chart
