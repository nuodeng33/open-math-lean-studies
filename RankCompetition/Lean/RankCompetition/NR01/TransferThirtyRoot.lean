module

public import RankCompetition.NR01.TransferNineWalk
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.ZMod.Basic

/-! An exact residue test for angular slack identities at
order thirty. All substitutions arise from one integral
polynomial evaluated at a primitive sixtieth root. -/

@[expose] public section
set_option autoImplicit false
open Finset Real Polynomial
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Odd.Thirty


local instance : Fact (Nat.Prime 421) := ⟨by norm_num⟩

def residue (k : ℕ) := 34 ^ k % 421

private theorem residue_order : IsPrimitiveRoot (34 : ZMod 421) 60 := by
  let g : ZMod 421 := 34
  have hp : g ^ 60 = 1 := by decide
  refine ⟨hp,?_⟩
  intro l he
  have hr : g ^ (l % 60) = 1 := by
    calc
      _ = g ^ (l % 60) * (g ^ 60) ^ (l / 60) := by rw [hp,one_pow,mul_one]
      _ = 1 := by rw [← pow_mul,← pow_add,Nat.mod_add_div]; exact he
  have hb : ∀ k : Fin 60, residue k.val = 1 → k.val = 0 := by decide
  apply Nat.dvd_of_mod_eq_zero
  apply hb ⟨l % 60,Nat.mod_lt _ (by decide)⟩
  have hh : ((34 ^ (l % 60) : ℕ) : ZMod 421) = 1 := by
    push_cast
    exact hr
  have h := congrArg ZMod.val hh
  rw [ZMod.val_natCast,ZMod.val_one] at h
  exact h

theorem reduce (P : ℤ[X]) (h : aeval (Gon.spin 60) P = 0) :
    aeval (34 : ZMod 421) P = 0 := by
  have hζ : IsPrimitiveRoot (Gon.spin 60) 60 :=
    Complex.isPrimitiveRoot_exp 60 (by decide)
  obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral (by decide)) h
  rw [hQ,← cyclotomic_eq_minpoly hζ (by decide),map_mul]
  apply mul_eq_zero_of_left
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def]
  exact residue_order.isRoot_cyclotomic (by decide)

abbrev Site := Fin 30
abbrev Label := Fin 9

noncomputable section

def sample (t : Site) := 2*slack 30 0 t

lemma trace (i : ℕ) (hi : i ≤ 120) :
    Gon.spin 60 ^ i + Gon.spin 60 ^ (120-i) =
      2*((cos ((i:ℝ)*theta 30):ℝ):ℂ) := by
  let z := Gon.spin 60
  have hz : z^60 = 1 := (Complex.isPrimitiveRoot_exp 60 (by decide)).pow_eq_one
  have hu : (z^i)^60 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
  have hh : z^(120-i) = conj (z^i) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (Gon.unit_conj (by decide) hu))
    rw [Gon.unit_conj (by decide) hu,← pow_add,Nat.add_sub_of_le hi,
      show 120 = 60*2 by rfl,pow_mul,hz,one_pow]
  have he : (z^i).re = cos ((i:ℝ)*theta 30) := by
    have ht : z^i = Complex.exp ((((i:ℝ)*theta 30:ℝ):ℂ)*Complex.I) := by
      unfold z Gon.spin
      rw [← Complex.exp_natCast_mul]
      unfold theta
      push_cast
      congr 1
      ring
    rw [ht,Complex.exp_ofReal_mul_I_re]
  change z^i + z^(120-i) = _
  rw [hh,← he]
  have ht (w : ℂ) : w + conj w = 2 * (w.re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  exact ht _

lemma sample_angle (i : Site) :
    sample i = 2*cos ((1:ℝ)*theta 30) - 2*cos (((2*i.val+59:ℕ):ℝ)*theta 30) := by
  have hh : (((2*i.val+59:ℕ):ℝ)*theta 30) =
      -((1-2*i.val)*theta 30)+2*π := by
    unfold theta
    push_cast
    ring
  rw [hh,cos_add_two_pi,cos_neg,one_mul,sample]
  unfold slack entry
  rw [show (0 : Site).val = 0 by rfl]
  push_cast
  ring

end

end RankCompetition.NR01.Odd.Thirty
