module

public import RankCompetition.TR05.JetDescend
public import RankCompetition.TR05.Confluent
public import RankCompetition.TR05.GroupDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
Single and double coefficient blocks in the affine Segre chart, including all amplitudes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q : Type} (H : Chart K Q)

def radialMask (q : Q) := (H.mask q).insertNone
def restOf (x : Option K → ℝ) (k : K) := x (some k)
def normalized (x : K → ℝ) : Option K → ℝ
  | none => 1
  | some i => x i

theorem prod_value (x : Option K → ℝ) (q : Q) :
    ∏ k ∈ radialMask H q, x k = x none * H.val (restOf x) q := by
  rw [radialMask,prod_insertNone]
  rfl

theorem eval_item {n : ℕ} [Fintype K] (x : Fin n → Option K → ℝ) (q : Q) (t : ℝ) :
    (item (radialMask H q) x).eval t = value x t none * H.val (restOf (value x t)) q := by
  rw [item,eval_prod,← prod_value]
  exact prod_congr rfl fun k _ => input_eval x k t

theorem mark_tangent (x : K → ℝ) (w : Option K → ℝ) :
    marked (radialMask H) (normalized x) w =
      tangent H x (w none, restOf w) := by
  funext q
  let a := normalized x
  have h₁ : HasDerivAt (fun t : ℝ => ∏ k ∈ radialMask H q, (a k + t * w k))
      (marked (radialMask H) a w q) 0 := by
    have h := HasDerivAt.fun_finsetProd (u:=radialMask H q) (f:=fun i t => a i + t*w i)
      (f':=w) (fun i _ => Chart.line (a i) (w i))
    simpa only [marked,LinearMap.coe_mk,AddHom.coe_mk,mul_zero,zero_mul,add_zero,smul_eq_mul,
      mul_comm] using h
  have he (t : ℝ) : ∏ k ∈ radialMask H q, (a k + t * w k) =
      (1 + t * w none) * H.val (x+t • restOf w) q :=
    prod_value H (a+t • w) q
  simp_rw [he] at h₁
  have h₂ := (Chart.line 1 (w none)).fun_mul (H.val_line x (restOf w) q)
  simp only [zero_mul,add_zero,zero_smul,one_mul] at h₂
  exact h₁.unique h₂

theorem chart_regular {r : ℕ} (x : Fin r → Pt K)
    (h : ∀ w : Fin r → Tang K, ∑ i, tangent H (x i) (w i) = 0 → w = 0) :
    Regular (radialMask H) r := by
  refine ⟨fun i => normalized (x i),?_⟩
  intro u hu
  simp only [mark_tangent] at hu
  have he := h (fun j => ((u j) none, restOf (u j))) hu
  funext i k
  have ht := congrFun he i
  cases k with
  | none => exact congrArg Prod.fst ht
  | some k => exact congrFun (congrArg Prod.snd ht) k

variable [Fintype K]

theorem one_value (x : Fin 1 → Option K → ℝ) (q : Q) :
    (item (radialMask H q) x).coeff 0 = x 0 none * H.val (restOf (x 0)) q := by
  rw [coeff_zero_eq_eval_zero,eval_item]
  simp [value]

theorem two_value (x : Fin 2 → Option K → ℝ) (q : Q) :
    (item (radialMask H q) x).coeff 1 =
      x 1 none * H.val (restOf (x 0)) q +
      x 0 none * H.der (restOf (x 0)) (restOf (x 1)) q := by
  have h := (item (radialMask H q) x).hasDerivAt 0
  have hv (t : ℝ) : value x t = x 0 + t • x 1 := by simp [value,Fin.sum_univ_two]
  have he (t : ℝ) : restOf (x 0 + t • x 1) = restOf (x 0) + t • restOf (x 1) := rfl
  simp_rw [eval_item,hv,he,← coeff_zero_eq_eval_zero,coeff_derivative] at h
  have hd := (Chart.line (x 0 none) (x 1 none)).fun_mul
    (H.val_line (restOf (x 0)) (restOf (x 1)) q)
  simpa using! h.unique hd

end RankCompetition.TR05.Jet
