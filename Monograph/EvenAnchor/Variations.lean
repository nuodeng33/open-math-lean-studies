module

public import MatrixCertificates.Degree32EvenProgram
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! First variations of the monic degree sixteen family in the manuscript. -/
@[expose] public section
namespace MultiplicationBudget.Even32.Manuscript
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
noncomputable section

abbrev V := Fin 16 → ℝ
abbrev Family := V → ℝ[X]
abbrev Variation := Fin 16 → ℝ[X]

/-- Strict Fréchet derivatives of all coefficients, recorded column by column. -/
def Jets (p : Family) (d : Variation) : Prop :=
  ∀ k : ℕ, ∃ L : V →L[ℝ] ℝ, HasStrictFDerivAt (fun v => (p v).coeff k) L 0 ∧
    ∀ j, L (Pi.single j 1) = (d j).coeff k

variable {p q : Family} {dp dq : Variation}

theorem Jets.constant (r : ℝ[X]) : Jets (fun _ => r) (fun _ => 0) := by
  intro k
  exact ⟨0,hasStrictFDerivAt_const _ _,fun _ => (coeff_zero _).symm⟩

theorem Jets.add (hp : Jets p dp) (hq : Jets q dq) :
    Jets (fun v => p v + q v) (fun j => dp j + dq j) := by
  intro k
  obtain ⟨A,ha,he⟩ := hp k
  obtain ⟨B,hb,hf⟩ := hq k
  refine ⟨A+B,?_,fun j => ?_⟩
  · simp only [coeff_add]
    exact ha.fun_add hb
  · change A _ + B _ = _
    rw [he,hf,coeff_add]

theorem Jets.mul (hp : Jets p dp) (hq : Jets q dq) :
    Jets (fun v => p v * q v) (fun j => p 0*dq j + dp j*q 0) := by
  intro k
  choose A ha he using hp
  choose B hb hf using hq
  let D (u : ℕ × ℕ) := (p 0).coeff u.1 • B u.2 + (q 0).coeff u.2 • A u.1
  have h (u : ℕ × ℕ) : HasStrictFDerivAt
      (fun v => (p v).coeff u.1 * (q v).coeff u.2) (D u) 0 :=
    (ha u.1).fun_mul (hb u.2)
  refine ⟨∑ u ∈ Finset.antidiagonal k, D u,?_,fun j => ?_⟩
  · simp only [coeff_mul]
    exact HasStrictFDerivAt.fun_sum (fun u _ => h u)
  · rw [sum_apply,coeff_add,coeff_mul,coeff_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (p 0).coeff u.1 * B u.2 (Pi.single j 1) +
      (q 0).coeff u.2 * A u.1 (Pi.single j 1) = _
    rw [he,hf,mul_comm ((q 0).coeff u.2)]

/-- Addition of independent coefficients to the chosen monomials. -/
def vary (b : ℝ[X]) (d : Variation) (v : V) : ℝ[X] :=
  b + ∑ i, C (v i) * d i

lemma vary_zero (b : ℝ[X]) (d : Variation) : vary b d 0 = b := by
  simp [vary]

theorem Jets.vary (b : ℝ[X]) (d : Variation) : Jets (Manuscript.vary b d) d := by
  intro k
  let E := fun i : Fin 16 => (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
  let L := fun i => (d i).coeff k • E i
  have hr (i) : HasStrictFDerivAt (fun v : V => (d i).coeff k * v i) (L i) 0 :=
    (E i).hasStrictFDerivAt.const_mul _
  have hc (v : V) : (Manuscript.vary b d v).coeff k =
      b.coeff k + ∑ i, (d i).coeff k * v i := by
    rw [Manuscript.vary,coeff_add,AddMonoidAlgebra.coeff_sum,sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => (coeff_C_mul ..).trans (mul_comm ..)
  refine ⟨∑ i, L i,?_,fun j => ?_⟩
  · simp only [hc]
    simpa only [zero_add] using (hasStrictFDerivAt_const (𝕜 := ℝ) (b.coeff k) (0:V)).fun_add
      (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ => hr i)
  · rw [sum_apply,Finset.sum_eq_single j]
    · change (d j).coeff k * (Pi.single j (1:ℝ) : V) j = _
      rw [Pi.single_eq_same,mul_one]
    · intro i _ h
      change (d i).coeff k * (Pi.single j (1:ℝ) : V) i = 0
      rw [Pi.single_eq_of_ne h,mul_zero]
    · simp

def lowMap (p : Family) (v : V) (i : Fin 16) : ℝ := (p v).coeff i.val

theorem Jets.matrix (hp : Jets p dp) :
    HasStrictFDerivAt (lowMap p) (fderiv ℝ (lowMap p) 0) 0 ∧
    LinearMap.toMatrix' (fderiv ℝ (lowMap p) 0).toLinearMap =
      (fun i j => (dp j).coeff i.val : Matrix (Fin 16) (Fin 16) ℝ) := by
  choose D hd he using hp
  have h : HasStrictFDerivAt (lowMap p) (ContinuousLinearMap.pi (fun i : Fin 16 => D i.val)) 0 :=
    hasStrictFDerivAt_pi.mpr fun i => hd i.val
  rw [h.hasFDerivAt.fderiv]
  refine ⟨h,?_⟩
  ext i j
  rw [LinearMap.toMatrix'_apply]
  exact he i.val j

end
end MultiplicationBudget.Even32.Manuscript
