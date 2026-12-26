module

public import RankCompetition.NR01.ShadowCircle
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.ZMod.Basic

/-!
# A residue test for chord incidences at order 42

The only implication used is from an exact complex equality to an equality
of residues. Every computation below uses ordinary kernel reduction.
-/

@[expose] public section
set_option autoImplicit false
open Polynomial
namespace RankCompetition.NR01.Odd.FortyTwo

local instance : Fact (Nat.Prime 630043) := ⟨by norm_num⟩

def residue (k : ℕ) := 124375 ^ k % 630043

private theorem residue_order : IsPrimitiveRoot (124375 : ZMod 630043) 42 := by
  let g : ZMod 630043 := 124375
  have hp : g ^ 42 = 1 := by decide
  refine ⟨hp,?_⟩
  intro l he
  have hr : g ^ (l % 42) = 1 := by
    calc
      _ = g ^ (l % 42) * (g ^ 42) ^ (l / 42) := by rw [hp,one_pow,mul_one]
      _ = 1 := by rw [← pow_mul,← pow_add,Nat.mod_add_div]; exact he
  have hb : ∀ k : Fin 42, residue k.val = 1 → k.val = 0 := by decide
  apply Nat.dvd_of_mod_eq_zero
  apply hb ⟨l % 42,Nat.mod_lt _ (by decide)⟩
  have hh : ((124375 ^ (l % 42) : ℕ) : ZMod 630043) = 1 := by
    push_cast
    exact hr
  have h := congrArg ZMod.val hh
  rw [ZMod.val_natCast,ZMod.val_one] at h
  exact h

private theorem reduce (P : ℤ[X]) (h : aeval (Gon.spin 42) P = 0) :
    aeval (124375 : ZMod 630043) P = 0 := by
  have hζ : IsPrimitiveRoot (Gon.spin 42) 42 :=
    Complex.isPrimitiveRoot_exp 42 (by decide)
  obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral (by decide)) h
  rw [hQ,← cyclotomic_eq_minpoly hζ (by decide),map_mul]
  apply mul_eq_zero_of_left
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def]
  exact residue_order.isRoot_cyclotomic (by decide)

def plus (i j k l p q : ℕ) :=
  (residue i + residue j) * residue (k+l) +
  (residue k + residue l) * residue (p+q) +
  (residue p + residue q) * residue (i+j)

def test (i j k l p q : ℕ) : Bool :=
  plus i j k l p q % 630043 == plus i j p q k l % 630043

theorem valid (i j k l p q : ℕ)
    (h : chordDet (Gon.spin 42 ^ i) (Gon.spin 42 ^ j) (Gon.spin 42 ^ k)
      (Gon.spin 42 ^ l) (Gon.spin 42 ^ p) (Gon.spin 42 ^ q) = 0) :
    test i j k l p q = true := by
  let g : ZMod 630043 := 124375
  have hres (n : ℕ) : (residue n : ZMod 630043) = g ^ n := by
    unfold residue g
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  have hz := reduce (chordDet (X^i) (X^j) (X^k) (X^l) (X^p) (X^q))
    (by simpa only [chordDet,map_mul,map_add,map_sub,map_pow,aeval_X] using h)
  simp only [chordDet,map_mul,map_add,map_sub,map_pow,aeval_X] at hz
  have he : (plus i j k l p q : ZMod 630043) = (plus i j p q k l : ZMod 630043) := by
    simp only [plus,Nat.cast_add,Nat.cast_mul,hres,pow_add]
    unfold g
    linear_combination hz
  unfold test
  rw [beq_iff_eq]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

end RankCompetition.NR01.Odd.FortyTwo
