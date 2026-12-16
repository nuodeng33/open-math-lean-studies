import O4V2Replay
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The physical degree-nine pencil. The affine multiplication operator has
invertible leading matrix, by a Bézout identity at the stationary quotient.
Its determinant is a constant nonzero multiple of a monic polynomial
of degree nine. The selected value is a root of this very polynomial. -/

open Set MvPolynomial
open scoped Classical
namespace MAIS.O4.V2.Pencil
noncomputable section
open Diamond

private def invH : Poly Unit :=
  MvPolynomial.C (1287325906988305347235554668544/2141981367840117986058109459168457) * X ()^8 +
  MvPolynomial.C (11833255122540692808784374420480/2141981367840117986058109459168457) * X ()^7 +
  MvPolynomial.C (-394531082175704615261531275054080/2141981367840117986058109459168457) * X ()^6 +
  MvPolynomial.C (-5504429546960445167019271349626368/2141981367840117986058109459168457) * X ()^5 +
  MvPolynomial.C (-527380934370993436330581087762432/112735861465269367687268918903603) * X ()^4 +
  MvPolynomial.C (14299338692158416705789966392333952/2141981367840117986058109459168457) * X ()^3 +
  MvPolynomial.C (14026879264619064979580400605784192/2141981367840117986058109459168457) * X ()^2 +
  MvPolynomial.C (19484048617288064691505672167925440/2141981367840117986058109459168457) * X ()^1 +
  MvPolynomial.C (31900450044794867614710306488861376/2141981367840117986058109459168457)

private def bez : Poly Unit :=
  MvPolynomial.C (6704822432230757016851847232/10709906839200589930290547295842285) * X ()^4 +
  MvPolynomial.C (1288135206489295227418658352/10709906839200589930290547295842285) * X ()^3 +
  MvPolynomial.C (-75941795631196743454387097728/563679307326346838436344594518015) * X ()^2 +
  MvPolynomial.C (-879906182723325444996716739960/2141981367840117986058109459168457) * X ()^1 +
  MvPolynomial.C (-1788611609011518131034844320448/10709906839200589930290547295842285)

set_option maxHeartbeats 1500000 in
private theorem inv_id : HH * invH + equations 9 rhs () * bez = 1 := by
  apply MvPolynomial.funext
  intro x
  simp only [map_add,map_mul,map_sub,map_pow,eval_C,eval_X,map_one,HH,
    invH,equations,rhs,bez]
  ring

abbrev Face : Type := Poly Unit ⧸ relations 9 rhs
def project : Poly Unit →ₐ[ℝ] Face := Ideal.Quotient.mkₐ ℝ (relations 9 rhs)
def basis9 : Module.Basis (Fin 9) ℝ Face :=
  (powerBasis rhs deg).reindex (finCongr (by simp))
def rep : Face →ₐ[ℝ] Matrix (Fin 9) (Fin 9) ℝ := Algebra.leftMulMatrix basis9
def alpha := - project (tests 0 true) * project invH

private theorem inv_prod : project HH * project invH = 1 := by
  have hr : project (equations 9 rhs ()) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_range_self (f:=equations 9 rhs) ()))
  have h := congrArg project inv_id
  simpa only [map_add,map_mul,hr,zero_mul,add_zero,map_one] using h

theorem factor (y : ℝ) :
    project (tests y true) = (algebraMap ℝ Face y - alpha) * project HH := by
  have he : tests y true = MvPolynomial.C y * HH + tests 0 true := by
    simp only [tests, map_sub, map_zero]
    ring
  have hc : project (MvPolynomial.C y) = algebraMap ℝ Face y := project.commutes y
  rw [he,map_add,map_mul,hc,sub_mul]
  unfold alpha
  rw [mul_assoc,mul_comm (project invH),inv_prod,mul_one,sub_neg_eq_add]

def characteristic := (rep alpha).charpoly

theorem degree : characteristic.natDegree = 9 := by
  unfold characteristic
  rw [Matrix.charpoly_natDegree_eq_dim]
  simp

section
variable {F : Type} [CommRing F] [Algebra ℝ F] {k : ℕ}
variable (r : F →ₐ[ℝ] Matrix (Fin k) (Fin k) ℝ)
def volume (x : F) : ℝ := (r x).det
def linearChar (x : F) : Polynomial ℝ := (r x).charpoly

private theorem factor_unit {u v : F} (h : u*v = 1) : volume r u ≠ 0 := by
  unfold volume
  have hh : (r u).det * (r v).det = 1 := by
    rw [← Matrix.det_mul,← map_mul,h,map_one,Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hh

private theorem factor_det {a u v : F} {y : ℝ} (h : u = (algebraMap ℝ F y - a) * v) :
    volume r u = (linearChar r a).eval y * volume r v := by
  unfold volume linearChar
  rw [h,map_mul,Matrix.det_mul,map_sub,r.commutes,Matrix.eval_charpoly]
  rfl
end

set_option maxRecDepth 4096 in
theorem nondeg : volume rep (project HH) ≠ 0 := factor_unit (F:=Face) (k:=9) rep (u:=project HH) (v:=project invH) inv_prod

set_option maxRecDepth 4096 in
theorem determinant (y : ℝ) :
    volume rep (project (tests y true)) = (linearChar rep alpha).eval y * volume rep (project HH) :=
  factor_det (F:=Face) (k:=9) rep (a:=alpha) (u:=project (tests y true)) (v:=project HH) (y:=y) (factor y)

theorem selected {b : ℝ} (hn : N b = 0) (hh : H b ≠ 0) :
    characteristic.eval (1/4 - 3 * C b^2 / H b) = 0 := by
  let x : Unit → ℝ := fun _ => b
  obtain ⟨f,hf⟩ := (Trace.point_range (relations 9 rhs) x).mpr ((root x).mpr hn)
  have h (p : Poly Unit) : f (project p) = aeval x p := by
    change f (Ideal.Quotient.mk _ p) = _
    rw [Trace.evaluation,hf]
  let y := 1/4 - 3 * C b^2 / H b
  have hz : f (project (tests y true)) = 0 := by
    have hH : aeval x HH = H b := by simp [HH,H,x]; ring
    have hC : aeval x CC = C b := by simp [CC,C,x]; ring
    rw [h]
    simp only [tests,map_mul,map_add,map_pow,aeval_C,hH,hC,Algebra.algebraMap_self_apply]
    unfold y
    field_simp <;> ring
  rw [factor,map_mul,map_sub,f.commutes,Algebra.algebraMap_self_apply,h HH] at hz
  have hH : aeval x HH = H b := by simp [HH,H,x]; ring
  have ya : y = f alpha := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hH.symm ▸ hh))
  have hc : Polynomial.aeval alpha characteristic = 0 := by
    apply Algebra.leftMulMatrix_injective basis9
    change rep _ = rep 0
    rw [← Polynomial.aeval_algHom_apply,map_zero]
    exact Matrix.aeval_self_charpoly (rep alpha)
  change characteristic.eval y = 0
  rw [ya,← Polynomial.coe_aeval_eq_eval,Polynomial.aeval_algHom_apply,hc,map_zero]

#print axioms degree
#print axioms nondeg
#print axioms determinant
#print axioms selected
end
end MAIS.O4.V2.Pencil
