module

public import TensorFrontiers.TR19.Isolation.Bound

/-!
# A rational separation bound for integer polynomials

Project the equations p(x) = p(y) = 0, z (x - y) = 1 onto the z axis.
For nonzero p the projected set is finite, including when p has repeated
roots. Its coefficient bound controls all reciprocal gaps between distinct
real roots. Only integer polynomial operations occur in the construction
of the denominator.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open TensorFrontiers.Exact Polynomial
open scoped Polynomial Classical

namespace TensorFrontiers.TR19.Isolation

variable {ι : Type*}

def merge (A B : Finset (ZPoly ι)) : Finset (ZPoly ι) := A ∪ B

theorem both_guards (A B : Test ι) : (A.both B).guards = merge A.guards B.guards := rfl

theorem implies_guards (A B : Test ι) : (A.implies B).guards = merge A.guards B.guards := rfl

def collect {κ : Type*} [Fintype κ] (f : κ → ZPoly ι) : Finset (ZPoly ι) :=
  Finset.univ.biUnion fun i => ({f i} : Finset (ZPoly ι))

theorem each_guards {κ : Type*} [Fintype κ] (f : κ → ZPoly ι) :
    (Test.each fun i => Test.eqZero (f i)).guards = collect f := rfl

/-- Integer part of block elimination, independent of the evaluation of a test. -/
def eliminate (L : List ι) (S : Finset (ZPoly ι)) : Finset (ZPoly ι) :=
  L.foldr (fun i B => projectOut (B.image (isolate i))) S

theorem some_guards (L : List ι) (A : Test ι) :
    (Test.someBlock L A).guards = eliminate L A.guards := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change projectOut ((Test.someBlock L A).guards.image (isolate i)) = _
    rw [ih]
    rfl

theorem every_guards (L : List ι) (A : Test ι) :
    (Test.everyBlock L A).guards = eliminate L A.guards :=
  some_guards L A.neg

namespace Gap

abbrev Label := Option Bool

def slot (p : ℤ[X]) (b : Bool) : ZPoly Label :=
  p.eval₂ (Int.castRingHom _) (MvPolynomial.X (some b))

def inverse : ZPoly Label :=
  MvPolynomial.X none * (MvPolynomial.X (some false) - MvPolynomial.X (some true)) - 1

def equations (p : ℤ[X]) : Test Label :=
  ((Test.eqZero (slot p false)).both (Test.eqZero (slot p true))).both (Test.eqZero inverse)

def test (p : ℤ[X]) : Test Label :=
  Test.someBlock [some false, some true] (equations p)

/-- Project the three equations using only the integral input data. -/
def family (p : ℤ[X]) : Finset ℤ[X] :=
  (eliminate [some false, some true]
    (merge (merge {slot p false} {slot p true}) {inverse})).image (univariate none)

theorem polynomials (p : ℤ[X]) : (test p).polynomials none = family p := by
  rw [Test.polynomials, test, some_guards, equations, both_guards, both_guards]
  rfl

theorem equations_sound (p : ℤ[X]) : (equations p).Sound :=
  ((Test.eqZero_sound _).both (Test.eqZero_sound _)).both (Test.eqZero_sound _)

theorem sound (p : ℤ[X]) : (test p).Sound := (equations_sound p).someBlock _

theorem slot_eval (p : ℤ[X]) (b : Bool) (v : Label → ℝ) :
    atPoint v (slot p b) = p.eval₂ (Int.castRingHom ℝ) (v (some b)) := by
  rw [slot, hom_eval₂, atPoint_X]
  have h : (atPoint v).comp (Int.castRingHom _) = Int.castRingHom ℝ :=
    Subsingleton.elim _ _
  rw [h]

theorem equations_iff (p : ℤ[X]) (v : Label → ℝ) :
    (equations p).accepts v ↔
      (p.eval₂ (Int.castRingHom ℝ) (v (some false)) = 0 ∧
       p.eval₂ (Int.castRingHom ℝ) (v (some true)) = 0) ∧
      v none * (v (some false) - v (some true)) = 1 := by
  simp [equations, Test.both, Test.eqZero, slot_eval, inverse, sub_eq_zero]

theorem accepts_iff (p : ℤ[X]) (z : ℝ) :
    (test p).accepts (axis none z) ↔
      ∃ x y : ℝ, p.eval₂ (Int.castRingHom ℝ) x = 0 ∧
        p.eval₂ (Int.castRingHom ℝ) y = 0 ∧ z * (x-y) = 1 := by
  rw [test, Test.someBlock_iff (equations_sound p)]
  constructor
  · rintro ⟨v, hv, he⟩
    rw [equations_iff, hv none (by simp), axis_self] at he
    exact ⟨_, _, he.1.1, he.1.2, he.2⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    let v : Label → ℝ
      | none => z
      | some false => x
      | some true => y
    refine ⟨v, ?_, (equations_iff p v).mpr ⟨⟨hx, hy⟩, hxy⟩⟩
    rintro (_ | (_ | _)) hi
    · exact (axis_self none z).symm
    · simp at hi
    · simp at hi

theorem finite {p : ℤ[X]} (hp : p ≠ 0) :
    {z : ℝ | (test p).accepts (axis none z)}.Finite := by
  let Z := (p.map (Int.castRingHom ℝ)).roots.toFinset
  have hZ (x : ℝ) (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) : x ∈ Z := by
    rw [← eval_map] at hx
    exact Multiset.mem_toFinset.mpr ((mem_roots (map_real_ne hp)).mpr hx)
  apply ((Z ×ˢ Z).image (fun a => (a.1 - a.2)⁻¹)).finite_toSet.subset
  intro z hz
  obtain ⟨x, y, hx, hy, hxy⟩ := (accepts_iff p z).mp hz
  exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hZ x hx, hZ y hy⟩,
    (eq_inv_of_mul_eq_one_left hxy).symm⟩

end Gap

def separation (p : ℤ[X]) : ℚ := 1 / (bound (Gap.family p) : ℚ)

theorem separation_pos (p : ℤ[X]) : 0 < separation p := by
  have hb := bound_pos (Gap.family p)
  unfold separation
  positivity

/-- A lower bound on every nonzero real root gap, with multiplicities ignored. -/
theorem separation_lt {p : ℤ[X]} (hp : p ≠ 0) {x y : ℝ}
    (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) (hy : p.eval₂ (Int.castRingHom ℝ) y = 0)
    (hxy : x ≠ y) : (separation p : ℝ) < |x-y| := by
  have ha := (Gap.accepts_iff p ((x-y)⁻¹)).mpr ⟨x, y, hx, hy, inv_mul_cancel₀ (sub_ne_zero.mpr hxy)⟩
  have h := finite_test_bound (Gap.sound p) (Gap.finite hp) ha
  rw [Gap.polynomials, abs_inv, ← one_div] at h
  unfold separation
  push_cast
  have hb : 0 < (bound (Gap.family p) : ℝ) := by exact_mod_cast bound_pos (Gap.family p)
  exact (one_div_lt hb (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr h

end TensorFrontiers.TR19.Isolation
