module

public import RankCompetition.NR01.GaleTenAngles
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.ZMod.Basic

/-!
# A residue test for chord incidences at order 40

The only implication used is from an exact complex equality to an equality
of residues. Every computation below uses ordinary kernel reduction.
-/

@[expose] public section
set_option autoImplicit false
open Polynomial
namespace RankCompetition.NR01.Odd.Ten.Forty

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

def residue (k : ℕ) := 12207 ^ k % 65521

private theorem residue_order : IsPrimitiveRoot (12207 : ZMod 65521) 40 := by
  let g : ZMod 65521 := 12207
  have hp : g ^ 40 = 1 := by decide
  refine ⟨hp,?_⟩
  intro l he
  have hr : g ^ (l % 40) = 1 := by
    calc
      _ = g ^ (l % 40) * (g ^ 40) ^ (l / 40) := by rw [hp,one_pow,mul_one]
      _ = 1 := by rw [← pow_mul,← pow_add,Nat.mod_add_div]; exact he
  have hb : ∀ k : Fin 40, residue k.val = 1 → k.val = 0 := by decide
  apply Nat.dvd_of_mod_eq_zero
  apply hb ⟨l % 40,Nat.mod_lt _ (by decide)⟩
  have hh : ((12207 ^ (l % 40) : ℕ) : ZMod 65521) = 1 := by
    push_cast
    exact hr
  have h := congrArg ZMod.val hh
  rw [ZMod.val_natCast,ZMod.val_one] at h
  exact h

private theorem reduce (P : ℤ[X]) (h : aeval (Gon.spin 40) P = 0) :
    aeval (12207 : ZMod 65521) P = 0 := by
  have hζ : IsPrimitiveRoot (Gon.spin 40) 40 :=
    Complex.isPrimitiveRoot_exp 40 (by decide)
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
  plus i j k l p q % 65521 == plus i j p q k l % 65521

theorem valid (i j k l p q : ℕ)
    (h : chordDet (Gon.spin 40 ^ i) (Gon.spin 40 ^ j) (Gon.spin 40 ^ k)
      (Gon.spin 40 ^ l) (Gon.spin 40 ^ p) (Gon.spin 40 ^ q) = 0) :
    test i j k l p q = true := by
  let g : ZMod 65521 := 12207
  have hres (n : ℕ) : (residue n : ZMod 65521) = g ^ n := by
    unfold residue g
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  have hz := reduce (chordDet (X^i) (X^j) (X^k) (X^l) (X^p) (X^q))
    (by simpa only [chordDet,map_mul,map_add,map_sub,map_pow,aeval_X] using h)
  simp only [chordDet,map_mul,map_add,map_sub,map_pow,aeval_X] at hz
  have he : (plus i j k l p q : ZMod 65521) = (plus i j p q k l : ZMod 65521) := by
    simp only [plus,Nat.cast_add,Nat.cast_mul,hres,pow_add]
    unfold g
    linear_combination hz
  unfold test
  rw [beq_iff_eq]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

theorem valid_triple {p q r s : ℕ} (h : triple p q r s) : test 0 q 1 r p s = true :=
  valid _ _ _ _ _ _ h.2.2.2.2

end RankCompetition.NR01.Odd.Ten.Forty
