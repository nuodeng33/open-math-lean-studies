import IsoInvariantHodge
import IsoInvariantWords
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Clearing the denominator in the reflection formula gives polynomial identities.
Their coefficients lie in the same field as the original tensor. -/
namespace IsoInvariant

open Matrix Finset
open scoped Classical

variable {K A I : Type*} [Field K] [Field A] [Algebra A K]

def DefinedOver (A : Type*) [Field A] [Algebra A K] (F : Form K I) : Prop :=
  ∃ c : (I → Label) → A, ∀ w, algebraMap A K (c w) = coeff F w

abbrev Variables := Bool × Axis
abbrev Poly (A : Type*) [Field A] := MvPolynomial Variables A

def columns (u v : V K) : Variables → K := fun j => if j.1 then u j.2 else v j.2
def column (r : Variables → K) (b : Bool) : V K := fun i => r (b,i)

omit [Field K] in
@[simp] theorem column_true (u v : V K) : column (columns u v) true = u := rfl
omit [Field K] in
@[simp] theorem column_false (u v : V K) : column (columns u v) false = v := rfl

noncomputable def normPolynomial (A : Type*) [Field A] (b : Bool) : Poly A :=
  ∑ i : Axis, MvPolynomial.X (b,i) * MvPolynomial.X (b,i)

theorem norm_eval (r : Variables → K) (b : Bool) :
    MvPolynomial.aeval r (normPolynomial A b) = column r b ⬝ᵥ column r b := by
  simp [normPolynomial, dotProduct, column]

noncomputable def entryPolynomial (A : Type*) [Field A] (b : Bool) : Label → Label → Poly A
  | none, none => normPolynomial A b
  | some i, some j => normPolynomial A b * (if j = i then 1 else 0) -
    2 * MvPolynomial.X (b,i) * MvPolynomial.X (b,j)
  | _, _ => 0

theorem entry_eval (r : Variables → K) (b : Bool)
    (hn : column r b ⬝ᵥ column r b ≠ 0) (l m : Label) :
    MvPolynomial.aeval r (entryPolynomial A b l m) =
      (column r b ⬝ᵥ column r b) * coord (act (rho (column r b)) (vec K l)) m := by
  cases l with
  | none =>
    cases m <;> simp [entryPolynomial, norm_eval, act, vec, coord]
  | some i =>
    cases m with
    | none => simp [entryPolynomial, act, vec, coord]
    | some j =>
      have hu : column r b ⬝ᵥ Pi.single i 1 = r (b,i) := by
        rw [dotProduct_single_one]; rfl
      simp only [entryPolynomial, map_sub, map_mul, norm_eval, apply_ite (MvPolynomial.aeval r),
        map_one, map_zero, map_ofNat, MvPolynomial.aeval_X, coord, act, vec, rho, mirror_apply,
        hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec, Pi.single_apply]
      have he : column r b j = r (b,j) := rfl
      rw [he, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hn]
      ring

variable [Fintype I]

theorem expand_coeff (F : Form K I) (z : I → X K) :
    F z = ∑ t : I → Label, (∏ i, coord (z i) (t i)) * coeff F t := by
  have he : (fun i => ∑ l : Label, coord (z i) l • vec K l) = z :=
    funext fun i => expand_vec (z i)
  refine (congrArg F he.symm).trans ?_
  rw [F.map_sum (fun i l => coord (z i) l • vec K l)]
  apply sum_congr rfl
  intro t _
  rw [F.map_smul_univ]
  rfl

noncomputable def readPolynomial (c : (I → Label) → A) (w : I → Label) (b : Bool) : Poly A :=
  ∑ t : I → Label, (∏ i, entryPolynomial A b (w i) (t i)) * MvPolynomial.C (c t)

theorem read_eval {F : Form K I} {c : (I → Label) → A}
    (hc : ∀ t, algebraMap A K (c t) = coeff F t) (r : Variables → K) (b : Bool)
    (hn : column r b ⬝ᵥ column r b ≠ 0) (w : I → Label) :
    MvPolynomial.aeval r (readPolynomial c w b) =
      (column r b ⬝ᵥ column r b) ^ Fintype.card I *
        coeff (pull (rho (column r b)) F) w := by
  rw [readPolynomial, map_sum, coeff, pull_apply, expand_coeff, mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [map_mul, map_prod, MvPolynomial.aeval_C, hc, entry_eval r b hn, prod_mul_distrib,
    prod_const, card_univ, mul_assoc]

theorem independent_norm {r : Variables → K} (hg : AlgebraicIndependent A r)
    (b : Bool) : column r b ⬝ᵥ column r b ≠ 0 := by
  intro hz
  have hp : normPolynomial A b = 0 := hg.eq_zero_of_aeval_eq_zero _ ((norm_eval _ _).trans hz)
  let t := columns (unitVec K 0) (unitVec K 0)
  have he := norm_eval (A := A) t b
  rw [hp, map_zero] at he
  cases b <;> simp [t, unit_dot] at he

theorem special_read {F : Form K I} (hc : DefinedOver A F)
    {u v : V K} (hg : AlgebraicIndependent A (columns u v)) (w : I → Label)
    (he : coeff (pull (rho u) F) w = coeff (pull (rho v) F) w)
    {x y : V K} (hx : x ⬝ᵥ x ≠ 0) (hy : y ⬝ᵥ y ≠ 0) :
    coeff (pull (rho x) F) w = coeff (pull (rho y) F) w := by
  obtain ⟨c,hc⟩ := hc
  have hp : normPolynomial A false ^ Fintype.card I * readPolynomial c w true =
      normPolynomial A true ^ Fintype.card I * readPolynomial c w false := by
    apply hg
    simp only [map_mul, map_pow, norm_eval, read_eval hc _ true (independent_norm hg true),
      read_eval hc _ false (independent_norm hg false), column_true, column_false, he]
    ring
  have hs := congrArg (MvPolynomial.aeval (columns x y) : Poly A →ₐ[A] K) hp
  simp only [map_mul, map_pow, norm_eval, read_eval hc (columns x y) true hx,
    read_eval hc (columns x y) false hy, column_true, column_false, ← mul_assoc] at hs
  rw [mul_comm ((y ⬝ᵥ y)^Fintype.card I)] at hs
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) hs

theorem special_reflect {F : Form K I} (hc : DefinedOver A F)
    {u v : V K} (hg : AlgebraicIndependent A (columns u v))
    (he : ∀ z : I → X K, F (fun i => act (rho u) (act (rho v) (z i))) = F z) :
    DoubleFixed F := by
  have hv := independent_norm hg false
  rw [column_false] at hv
  have hh : pull (rho u) F = pull (rho v) F := by
    ext z
    simpa only [pull_apply, act_involutive hv] using he (fun i => act (rho v) (z i))
  intro x y hx hy z
  have hxy : pull (rho x) F = pull (rho y) F := by
    apply sub_eq_zero.mp
    apply coeff_zero
    intro w
    exact sub_eq_zero.mpr (special_read hc hg w (by rw [hh]) hx hy)
  have ht := DFunLike.congr_fun hxy (fun i => act (rho y) (z i))
  simpa only [pull_apply, act_involutive hy] using ht

end IsoInvariant
