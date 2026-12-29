module

public import RankCompetition.TR05.JetProbe

/-!
Resolve each two-root functional into two ordinary coefficient extractions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial

variable {a b : ℕ} {z s : ℝ}

def package (d : ℕ) (c : Fin d → ℝ) : ℝ[X] :=
  ∑ j, C (c j) * X^j.val

theorem package_coeff (d : ℕ) (c : Fin d → ℝ) (i : Fin d) :
    (package d c).coeff i.val = c i := by
  rw [package,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,coeff_C_mul_X_pow,← Fin.ext_iff,sum_ite_eq,mem_univ,ite_true]

/-- A functional that kills multiples of X^(a+1) is a coefficient
functional after multiplication by a polynomial. -/
theorem represent (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ p, X^(a+1) ∣ p → L p = 0) :
    ∃ M : ℝ[X], ∀ f, L f = (M*f).coeff a := by
  let M := package (a+1) fun j => L (X^(a-j.val))
  let R : ℝ[X] →ₗ[ℝ] ℝ := (lcoeff ℝ a).comp (LinearMap.mulLeft ℝ M)
  have he : L = R := by
    refine through_powers fun n => ?_
    change L (X^n) = (M*X^n).coeff a
    rw [coeff_mul_X_pow']
    by_cases hn : n ≤ a
    · rw [ite_eq_left hn]
      let j : Fin (a+1) := ⟨a-n,by omega⟩
      have ec := package_coeff (a+1) (fun k => L (X^(a-k.val))) j
      change L (X^n) = M.coeff j.val
      exact (show L (X^n) = L (X^(a-j.val)) from by
        rw [show a-j.val = n from by dsimp [j];omega]).trans ec.symm
    rw [ite_eq_right hn]
    exact hL _ (pow_dvd_pow X (by omega))
  exact ⟨M,fun f => LinearMap.congr_fun he f⟩

theorem supported (L : ℝ[X] →ₗ[ℝ] ℝ) (z : ℝ)
    (hL : ∀ p, (X-C z)^(a+1) ∣ p → L p = 0) :
    ∃ M : ℝ[X], ∀ f, L f = (M * taylor z f).coeff a := by
  have hx : ∀ p, X^(a+1) ∣ p → (L.comp (taylor (-z))) p = 0 := by
    rintro p ⟨u,rfl⟩
    apply hL
    rw [taylor_mul,taylor_pow,taylor_X,map_neg,← sub_eq_add_neg]
    exact dvd_mul_right _ _
  obtain ⟨M,hM⟩ := represent _ hx
  refine ⟨M,fun f => ?_⟩
  simpa only [LinearMap.comp_apply,taylor_taylor,neg_add_cancel,taylor_zero] using hM (taylor z f)

theorem separate (hc : (a+1:ℝ)*z = (b+1:ℝ)*s) (hne : z ≠ -s) :
    ∃ M N : ℝ[X], ∀ f,
      extractAt (a+1+(b+1)) z s f =
        (M * taylor z f).coeff a + (N * taylor (-s) f).coeff b := by
  let L := extractAt (a+1+(b+1)) z s
  let U := (X-C z)^(a+1)
  let W := (X-C (-s))^(b+1)
  have hz : IsCoprime U W :=
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow
  have hzero : ∀ f, U*W ∣ f → L f = 0 := by
    intro f hf
    exact killed a (b+1) z s (by simpa using hc) (by simpa [U,W] using hf)
  obtain ⟨A,B,h⟩ := hz
  obtain ⟨M,hM⟩ := supported (a:=a) (L.comp (LinearMap.mulLeft ℝ (B*W))) z (by
    rintro p ⟨g,rfl⟩
    exact hzero _ ⟨B*g,by simp only [U,LinearMap.mulLeft_apply]; ring⟩)
  obtain ⟨N,hN⟩ := supported (a:=b) (L.comp (LinearMap.mulLeft ℝ (A*U))) (-s) (by
    rintro p ⟨g,rfl⟩
    exact hzero _ ⟨A*g,by simp only [W,LinearMap.mulLeft_apply]; ring⟩)
  refine ⟨M,N,fun f => ?_⟩
  rw [← hM,← hN,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply,← map_add,← add_mul,add_comm (B*W),h,one_mul]

end RankCompetition.TR05.Jet
