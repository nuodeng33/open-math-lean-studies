import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Convert
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A coordinatewise fixed-point argument in the adic topology, with a
single prescribed residue class. It will be applied to the packet rows. -/
namespace MF25.ReflectionSixthPacket.Adic
open scoped Pointwise
variable {R ι : Type} [CommRing R] {I : Ideal R} {x y z : ι → R}
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

def Close (I : Ideal R) (n : ℕ) (x y : ι → R) := ∀ i, x i-y i ∈ I^n

lemma congruent {n : ℕ} {a b : R} :
    a ≡ b [SMOD (I^n • ⊤ : Submodule R R)] ↔ a-b ∈ I^n := by
  rw [SModEq.sub_mem]
  change a-b ∈ I^n * (⊤:Ideal R) ↔ _
  rw [Ideal.mul_top]

lemma Close.refl (I : Ideal R) (n : ℕ) (x : ι → R) : Close I n x x :=
  fun i => by simp

lemma Close.base (I : Ideal R) (x y : ι → R) : Close I 0 x y :=
  fun i => by simp

lemma Close.symm {n : ℕ} (h : Close I n x y) : Close I n y x := by
  intro i
  simpa only [neg_sub] using (I^n).neg_mem (h i)

lemma Close.trans {n : ℕ} (h : Close I n x y) (h' : Close I n y z) : Close I n x z := by
  intro i
  simpa only [sub_add_sub_cancel] using (I^n).add_mem (h i) (h' i)

lemma Close.eq [IsHausdorff I R] (h : ∀ n, Close I n x y) : x=y := by
  funext i
  apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
  exact fun n => congruent.mpr (h n i)

theorem adic_fixed_point [IsAdicComplete I R] (a : ι → R) (step : (ι → R) → ι → R)
    (ha : Close I 1 (step a) a)
    (contraction : ∀ x y n, Close I 1 x a → Close I 1 y a →
      Close I n x y → Close I (n+1) (step x) (step y)) :
    ∃! z, Close I 1 z a ∧ step z=z := by
  let u : ℕ → ι → R := fun n => step^[n] a
  have succ (n : ℕ) : u (n+1)=step (u n) := Function.iterate_succ_apply' _ _ _
  have inside (n : ℕ) : Close I 1 (u n) a := by
    induction n with
    | zero => exact Close.refl _ _ _
    | succ n ih =>
      rw [succ]
      exact (contraction _ _ 0 ih (Close.refl _ _ _) (Close.base _ _ _)).trans ha
  have cauchy (n m : ℕ) (h : n ≤ m) : Close I n (u n) (u m) := by
    induction n generalizing m with
    | zero => exact Close.base _ _ _
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [succ,succ]
        exact contraction _ _ _ (inside n) (inside m) (ih m (by omega))
  have limit (i : ι) : ∃ r : R, ∀ n, u n i-r ∈ I^n := by
    obtain ⟨r,h⟩ := IsPrecomplete.prec' (I:=I) (fun n => u n i)
      (fun {n m} hn => congruent.mpr (cauchy n m hn i))
    exact ⟨r,fun n => congruent.mp (h n)⟩
  choose r hr using limit
  have hcl (n : ℕ) : Close I n (u n) r := fun i => hr i n
  have har := (hcl 1).symm.trans (inside 1)
  have fixed : step r=r := by
    apply Close.eq (I:=I)
    intro n
    cases n with
    | zero => exact Close.base _ _ _
    | succ n =>
      have h := contraction _ _ n har (inside n) (hcl n).symm
      rw [←succ] at h
      exact h.trans (hcl _)
  refine ⟨r,⟨har,fixed⟩,?_⟩
  rintro z ⟨hz,hf⟩
  apply Close.eq (I:=I)
  intro n
  induction n with
  | zero => exact Close.base _ _ _
  | succ n ih =>
    have h := contraction _ _ n hz har ih
    rwa [hf,fixed] at h

#print axioms adic_fixed_point
end MF25.ReflectionSixthPacket.Adic

namespace MF25.ReflectionSixthPacket.Adic
open MvPolynomial
open scoped Pointwise
noncomputable section
variable {R ι : Type} [CommRing R] [Fintype ι] {I : Ideal R} {a x y : ι → R}
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

omit [Fintype ι] in
theorem eval_close {n : ℕ} (h : Close I n x y) (p : MvPolynomial ι R) :
    eval x p - eval y p ∈ I^n := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact (I^n).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,eval_X,eval_X]
    have e : eval x p*x i-eval y p*y i =
        x i*(eval x p-eval y p)+eval y p*(x i-y i) := by ring
    rw [e]
    exact (I^n).add_mem ((I^n).mul_mem_left _ hp) ((I^n).mul_mem_left _ (h i))

def deriv (a v : ι → R) (p : MvPolynomial ι R) :=
  ∑ i, eval a (pderiv i p) * v i

lemma deriv_add (a v : ι → R) (p q : MvPolynomial ι R) :
    deriv a v (p+q)=deriv a v p+deriv a v q := by
  simp only [deriv,map_add,add_mul,Finset.sum_add_distrib]

lemma deriv_mul_X (a v : ι → R) (p : MvPolynomial ι R) (j : ι) :
    deriv a v (p*X j)=deriv a v p * a j + eval a p * v j := by
  classical
  simp only [deriv,pderiv_mul,pderiv_X,map_add,map_mul,eval_X,add_mul,
    Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · simp [Pi.single_apply,apply_ite]

theorem remainder_bound {n : ℕ} (hx : Close I 1 x a) (hy : Close I 1 y a)
    (h : Close I n x y) (p : MvPolynomial ι R) :
    eval x p - eval y p - deriv a (x-y) p ∈ I^(n+1) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [deriv]
  | add p q hp hq =>
    rw [map_add,map_add,deriv_add,add_sub_add_comm,add_sub_add_comm]
    exact (I^(n+1)).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,eval_X,eval_X,deriv_mul_X]
    have e : eval x p*x i-eval y p*y i-(deriv a (x-y) p * a i + eval a p * (x-y) i)=
        a i*(eval x p-eval y p-deriv a (x-y) p) +
        (eval x p-eval y p)*(x i-a i) + (x i-y i)*(eval y p-eval a p) := by
      rw [Pi.sub_apply]
      ring
    rw [e]
    have h1 := Ideal.mul_mem_mul (eval_close h p) (hx i)
    have h2 := Ideal.mul_mem_mul (h i) (eval_close hy p)
    rw [←pow_add] at h1 h2
    exact (I^(n+1)).add_mem ((I^(n+1)).add_mem ((I^(n+1)).mul_mem_left _ hp) h1) h2

theorem linear_close {n : ℕ} (g : (ι → R) →ₗ[R] (ι → R)) (h : Close I n x y) :
    Close I n (g x) (g y) := by
  classical
  have e : x-y=∑ i, (x i-y i) • (Pi.single i 1 : ι → R) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  intro i
  rw [←Pi.sub_apply,←map_sub,e,map_sum,Finset.sum_apply]
  apply Ideal.sum_mem
  intro j _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact (I^n).mul_mem_right _ (h j)

#print axioms remainder_bound
#print axioms linear_close
end
end MF25.ReflectionSixthPacket.Adic

/-! Formal simple-root lifting with all compatibility stages. -/
namespace MF25.ReflectionSixthPacket.Adic
open MvPolynomial
open scoped Pointwise
noncomputable section
variable {R ι : Type} [CommRing R] [Fintype ι]
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

theorem unique_implicit (I : Ideal R) [IsAdicComplete I R]
    (p : ι → MvPolynomial ι R) (a : ι → R)
    (ha : ∀ i, eval a (p i) ∈ I)
    (J : (ι → R) ≃ₗ[R] (ι → R))
    (hJ : ∀ v i, J v i=∑ j, eval a (pderiv j (p i)) * v j) :
    ∃! x, (∀ i, x i-a i ∈ I) ∧ ∀ i, eval x (p i)=0 := by
  let F : (ι → R) → ι → R := fun x i => eval x (p i)
  let step := fun x => x - J.symm (F x)
  have he (x : ι → R) : step x=x ↔ ∀ i, eval x (p i)=0 := by
    have h : step x=x ↔ F x=0 := by
      simp only [step,sub_eq_self]
      exact ⟨fun e => J.symm.injective (e.trans (map_zero J.symm).symm),fun e => by rw [e,map_zero]⟩
    rw [h]
    exact ⟨fun e i => congrFun e i,fun e => funext e⟩
  have hbase : Close I 1 (F a) 0 := by
    intro i
    rw [Pi.zero_apply,sub_zero,pow_one]
    exact ha i
  have ha' : Close I 1 (step a) a := by
    have h := linear_close J.symm.toLinearMap hbase
    rw [LinearMap.map_zero] at h
    intro i
    have hi : J.symm (F a) i-0 ∈ I^1 := h i
    change a i-J.symm (F a) i-a i ∈ I^1
    rw [show a i-J.symm (F a) i-a i= -(J.symm (F a) i-0) by ring]
    exact (I^1).neg_mem hi
  have hc (x y : ι → R) (n : ℕ) (hx : Close I 1 x a) (hy : Close I 1 y a)
      (h : Close I n x y) : Close I (n+1) (step x) (step y) := by
    have hF : Close I (n+1) (F x-F y) (J (x-y)) := by
      intro i
      rw [hJ]
      exact remainder_bound hx hy h (p i)
    have hm := linear_close J.symm.toLinearMap hF
    intro i
    have hv : J.symm (F x-F y) i-J.symm (J (x-y)) i ∈ I^(n+1) := hm i
    rw [map_sub,J.symm_apply_apply,Pi.sub_apply,Pi.sub_apply] at hv
    change x i-J.symm (F x) i-(y i-J.symm (F y) i) ∈ I^(n+1)
    rw [show x i-J.symm (F x) i-(y i-J.symm (F y) i)=
      -(J.symm (F x) i-J.symm (F y) i-(x i-y i)) by ring]
    exact (I^(n+1)).neg_mem hv
  have h := adic_fixed_point a step ha' hc
  simpa only [Close,pow_one,he] using h

#print axioms unique_implicit
end
end MF25.ReflectionSixthPacket.Adic

namespace MF25.ReflectionSixthPacket.Adic
open PowerSeries
noncomputable section
variable {K : Type} [Field K] {n : ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

def tangent (p : Fin n → MvPolynomial (Fin n) K⟦X⟧) (a : Fin n → K) :
    Matrix (Fin n) (Fin n) K⟦X⟧ :=
  fun i j => MvPolynomial.eval (C ∘ a) (MvPolynomial.pderiv j (p i))

/-- In particular, for n=11, after dividing the rows by their respective
weights it suffices to test the constant terms at the proposed center. -/
theorem series_implicit (p : Fin n → MvPolynomial (Fin n) K⟦X⟧) (a : Fin n → K)
    (ha : ∀ i, constantCoeff (MvPolynomial.eval (C ∘ a) (p i))=0)
    (hj : ((tangent p a).map constantCoeff).det ≠ 0) :
    ∃! x : Fin n → K⟦X⟧, (∀ i, constantCoeff (x i)=a i) ∧
      ∀ i, MvPolynomial.eval x (p i)=0 := by
  let I := Ideal.span ({X}:Set K⟦X⟧)
  let J := tangent p a
  have hu : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_constantCoeff,RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hj
  have h0 : ∀ i, MvPolynomial.eval (C ∘ a) (p i) ∈ I :=
    fun i => Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr (ha i))
  have result := unique_implicit I p (C ∘ a) h0 (J.toLinearEquiv' hu.invertible)
    (fun _ _ => rfl)
  simpa only [I,Ideal.mem_span_singleton,X_dvd_iff,map_sub,Function.comp_apply,
    constantCoeff_C,sub_eq_zero] using result

#print axioms series_implicit
end
end MF25.ReflectionSixthPacket.Adic
