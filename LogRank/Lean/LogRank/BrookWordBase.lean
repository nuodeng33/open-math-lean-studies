module

public import LogRank.JetUnits

/-! A graded shuffle table gives a commutative real algebra of coefficient vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Moment Jet
open scoped Classical

/-- Structure constants, with the output word indexing the rows. -/
structure ShuffleTable (I : Type) [Fintype I] where
  mat : Matrix I (I × I) ℝ
  nil : I
  deg : I → ℕ
  deg_zero : ∀ i, deg i = 0 ↔ i = nil
  degree : ∀ i j w, deg i + deg j ≠ deg w → mat w (i,j) = 0
  unit : ∀ i w, mat w (nil,i) = if w = i then 1 else 0
  comm : ∀ i j w, mat w (i,j) = mat w (j,i)
  assoc : ∀ x y z w, (∑ i, mat w (i,z) * mat i (x,y)) =
    ∑ i, mat w (x,i) * mat i (y,z)

variable {I : Type} [Fintype I]

/-- The type wrapper prevents pointwise multiplication from being inferred. -/
structure ShuffleRing (T : ShuffleTable I) where
  entries : I → ℝ

namespace ShuffleRing

variable (T : ShuffleTable I)

def unpack : ShuffleRing T ≃ (I → ℝ) where
  toFun := entries
  invFun := mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : AddCommGroup (ShuffleRing T) := (unpack T).addCommGroup

def additive : ShuffleRing T ≃+ (I → ℝ) where
  toEquiv := unpack T
  map_add' := fun _ _ => rfl

instance : Mul (ShuffleRing T) :=
  ⟨fun a b => ⟨T.mat *ᵥ tens a.entries b.entries⟩⟩

instance : One (ShuffleRing T) := ⟨⟨fun i => if i = T.nil then 1 else 0⟩⟩

variable {T}

theorem entries_mul (a b : ShuffleRing T) :
    (a*b).entries = T.mat *ᵥ tens a.entries b.entries := rfl

theorem entries_one (T : ShuffleTable I) :
    (1 : ShuffleRing T).entries = fun i => if i = T.nil then 1 else 0 := rfl

theorem entries_zero (T : ShuffleTable I) :
    (0 : ShuffleRing T).entries = 0 := rfl

theorem entries_add (a b : ShuffleRing T) :
    (a+b).entries = a.entries + b.entries := rfl

@[ext] theorem ext {a b : ShuffleRing T} (h : ∀ i, a.entries i = b.entries i) :
    a = b := (unpack T).injective (funext h)

theorem flip (a b : ShuffleRing T) : a * b = b * a := by
  ext w
  simp only [entries_mul,mulVec,dotProduct,Fintype.sum_prod_type,tens]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [T.comm j i,mul_comm (a.entries j)]

theorem unit_mul (a : ShuffleRing T) : 1 * a = a := by
  ext w
  simp [entries_mul,entries_one,mulVec,dotProduct,Fintype.sum_prod_type,
    tens,ite_mul,mul_ite,T.unit]

theorem zero_times (a : ShuffleRing T) : 0 * a = 0 := by
  ext w
  simp [entries_mul,entries_zero,mulVec,dotProduct,tens]

theorem times_add (a b c : ShuffleRing T) : a * (b+c) = a*b + a*c := by
  ext w
  simp only [entries_mul,entries_add,mulVec,dotProduct,tens,Pi.add_apply,
    mul_add,sum_add_distrib]

instance (T : ShuffleTable I) : CommRing (ShuffleRing T) where
  mul_comm := flip
  mul_assoc a b c := (unpack T).injective
    (Jet.associative T.mat T.assoc a.entries b.entries c.entries)
  one_mul := unit_mul
  mul_one a := (flip a 1).trans (unit_mul a)
  zero_mul := zero_times
  mul_zero a := (flip a 0).trans (zero_times a)
  left_distrib := times_add
  right_distrib a b c := by rw [flip,times_add,flip c a,flip c b]

instance (T : ShuffleTable I) : Module ℝ (ShuffleRing T) :=
  AddEquiv.module ℝ (additive T)

def coeff (T : ShuffleTable I) : ShuffleRing T ≃ₗ[ℝ] (I → ℝ) :=
  AddEquiv.linearEquiv ℝ (additive T)

theorem entries_smul (r : ℝ) (a : ShuffleRing T) :
    (r • a).entries = r • a.entries := rfl

theorem scale_mul (r : ℝ) (a b : ShuffleRing T) : (r • a) * b = r • (a*b) := by
  ext w
  rw [entries_mul,entries_smul,entries_smul,entries_mul,← mulVec_smul]
  have h : tens (r • a.entries) b.entries = r • tens a.entries b.entries := by
    funext p
    exact mul_assoc _ _ _
  rw [h]

instance (T : ShuffleTable I) : Algebra ℝ (ShuffleRing T) :=
  Algebra.ofModule scale_mul (fun r a b => by rw [mul_comm,scale_mul,mul_comm b])

instance (T : ShuffleTable I) : FiniteDimensional ℝ (ShuffleRing T) :=
  (coeff T).symm.finiteDimensional

end ShuffleRing
end LogRank.Square.Fast.Brook
