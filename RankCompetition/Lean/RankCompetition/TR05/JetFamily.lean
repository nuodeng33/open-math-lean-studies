module

public import RankCompetition.TR05.JetRobust
public import Mathlib.Algebra.Polynomial.Derivative

/-!
Polynomial-valued families with a finite and differentiable coefficient expansion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A finite expansion into fixed polynomials with scalar polynomial weights.
The derivative argument is the actual derivative on straight lines. -/
inductive Family : (Z → ℝ[X]) → (Z → Z → ℝ[X]) → Prop
  | basic (p : ℝ[X]) (a : Z → ℝ) (d : Z → Z → ℝ)
      (ha : IsPoly a) (hd : ∀ z u, HasDerivAt (fun s : ℝ => a (z + s • u)) (d z u) 0) :
      Family (fun z => C (a z) * p) (fun z u => C (d z u) * p)
  | add {f g : Z → ℝ[X]} {df dg : Z → Z → ℝ[X]}
      (hf : Family f df) (hg : Family g dg) :
      Family (fun z => f z + g z) (fun z u => df z u + dg z u)

namespace Family
variable {f g : Z → ℝ[X]} {df dg : Z → Z → ℝ[X]}

theorem const (p : ℝ[X]) : Family (fun _ : Z => p) (fun _ _ => 0) := by
  simpa only [map_one,one_mul,map_zero,zero_mul] using
    (basic (Z := Z) p (fun _ => 1) (fun _ _ => 0) (IsPoly.const _) fun _ _ => hasDerivAt_const _ _)

theorem mul (hf : Family f df) (hg : Family g dg) :
    Family (fun z => f z * g z) (fun z u => df z u * g z + f z * dg z u) := by
  induction hf with
  | add _ _ i j =>
    simp only [add_mul]
    simp_rw [add_add_add_comm (_ * g _) (_ * g _) _ _]
    exact i.add j
  | basic p a d ha hd =>
    induction hg with
    | add _ _ i j =>
      simp only [mul_add]
      simp_rw [add_add_add_comm (C (d _ _) * p * _) (C (d _ _) * p * _) _ _]
      exact i.add j
    | basic q b e hb he =>
      convert basic (p*q) (fun z => a z * b z) (fun z u => d z u * b z + a z * e z u)
        (ha.mul hb) (fun z u => by simpa only [zero_smul,add_zero] using (hd z u).fun_mul (he z u)) using 1
      · funext x
        rw [map_mul];ring
      · funext x y
        rw [map_add,map_mul,map_mul];ring

theorem sum {ι : Type} (S : Finset ι) {p : ι → Z → ℝ[X]} {d : ι → Z → Z → ℝ[X]}
    (h : ∀ i ∈ S, Family (p i) (d i)) :
    Family (fun z => ∑ i ∈ S, p i z) (fun z u => ∑ i ∈ S, d i z u) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem product {ι : Type} [DecidableEq ι] (S : Finset ι)
    {p : ι → Z → ℝ[X]} {d : ι → Z → Z → ℝ[X]}
    (h : ∀ i ∈ S, Family (p i) (d i)) :
    Family (fun z => ∏ i ∈ S, p i z)
      (fun z u => ∑ i ∈ S, d i z u * ∏ j ∈ S.erase i, p j z) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty];exact const 1
  | @insert i S hi ih =>
    have e (z u : Z) :
        ∑ j ∈ insert i S, d j z u * ∏ k ∈ (insert i S).erase j, p k z =
        d i z u * ∏ k ∈ S, p k z + p i z * ∑ j ∈ S, d j z u * ∏ k ∈ S.erase j, p k z := by
      rw [sum_insert hi,erase_insert hi,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [erase_insert_of_ne hji.symm,prod_insert (notMem_mono (erase_subset _ _) hi)]
      ring
    simp only [prod_insert hi,e]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem polynomial (hf : Family f df) {W : Type} [AddCommGroup W] [Module ℝ W]
    {a : W → Z} (ha : PMap a) (L : W → ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ p, IsPoly (fun w => L w p)) : IsPoly (fun w => L w (f (a w))) := by
  induction hf with
  | add _ _ i j => simp only [map_add];exact i.add j
  | basic p b d hb hd =>
    simp only [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
    exact (hb.comp ha).mul (hL p)

theorem line (hf : Family f df) (L : ℝ[X] →ₗ[ℝ] ℝ) (z u : Z) :
    HasDerivAt (fun s : ℝ => L (f (z+s • u))) (L (df z u)) 0 := by
  induction hf with
  | add _ _ i j => simp only [map_add]; exact i.add j
  | basic p a d ha hd =>
    simp only [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
    exact (hd z u).mul_const (L p)

end Family

end RankCompetition.TR05.Jet
