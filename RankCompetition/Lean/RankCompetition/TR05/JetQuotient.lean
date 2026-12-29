module

public import RankCompetition.TR05.JetTruncate

/-!
Work in the real polynomial quotient of each block. The coefficient of order m−1 is well defined there.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial

abbrev powers (m : ℕ) : Ideal ℝ[X] := Ideal.span {X ^ m}

abbrev Local (m : ℕ) := ℝ[X] ⧸ powers m

def red (m : ℕ) : ℝ[X] →ₐ[ℝ] Local m := Ideal.Quotient.mkₐ ℝ (powers m)

theorem red_eq {m : ℕ} {p q : ℝ[X]} :
    red m p = red m q ↔ X^m ∣ p - q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem red_onto (m : ℕ) : Function.Surjective (red m) :=
  Ideal.Quotient.mk_surjective

theorem red_inv (m : ℕ) (p : ℝ[X]) (h : p.coeff 0 ≠ 0) :
    ∃ v : Local m, v * red m p = 1 := by
  let a := C (p.coeff 0)⁻¹
  have hd : X ∣ 1 - a * p := by
    rw [X_dvd_iff,coeff_sub,coeff_one,ite_eq_left rfl,coeff_C_mul,inv_mul_cancel₀ h,sub_self]
  obtain ⟨b,hb⟩ := hd
  have hc : IsCoprime p X := ⟨a,b,by rw [mul_comm b,← hb]; ring⟩
  obtain ⟨u,v,hu⟩ := hc.pow_right (n:=m)
  refine ⟨red m u, ?_⟩
  rw [← map_mul,← map_one (red m),red_eq]
  exact ⟨-v,by rw [← hu]; ring⟩

def lastCoeff (m : ℕ) (h : 0 < m) : Local m →ₗ[ℝ] ℝ :=
  ((powers m).restrictScalars ℝ).liftQ (lcoeff ℝ (m-1)) (by
    intro f hf
    exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (show f ∈ powers m from hf))
      (m-1) (by omega))

theorem last_red {m : ℕ} (h : 0 < m) (p : ℝ[X]) :
    lastCoeff m h (red m p) = p.coeff (m-1) := rfl

variable {K : Type}

theorem encode (m : ℕ) (f : K → Local m) :
    ∃ x : Fin m → K → ℝ, ∀ k, red m (input x k) = f k := by
  choose g hg using fun k => red_onto m (f k)
  refine ⟨readPoly m g,fun k => ?_⟩
  rw [← hg k,red_eq]
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [coeff_sub,input_coeff g k hi,sub_self]

end RankCompetition.TR05.Jet
