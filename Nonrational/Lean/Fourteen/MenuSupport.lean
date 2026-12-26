module

public import Fourteen.Menu
public import Fourteen.TransferShared
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Affine support menus over a real subfield

A strategy fixes a labelled list of points with coordinates in the chosen subfield.
The responding affine form has arbitrary real coefficients. Its support records zero
at a tight point and one at a strictly positive point. We impose no general position
or extremality restriction on the strategies.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Menu

open StructureCompetition

/-- Every list with coordinates in `K` is allowed. -/
abbrev Config (n : ℕ) (K : Subfield ℝ) :=
  {p : Fin n → Point // ∀ i k, p i k ∈ K}

/-- Positive support indicators of real affine forms nonnegative on the list. -/
def outputs {n : ℕ} (p : Fin n → Point) : Set (Profile n) :=
  {x | ∃ A : Point →ᵃ[ℝ] ℝ, (∀ i, 0 ≤ A (p i)) ∧
    ∀ i, x i = if 0 < A (p i) then 1 else 0}

def strategy (n : ℕ) (K : Subfield ℝ) (p : Config n K) : Set (Profile n) :=
  outputs p.val

variable {n : ℕ} {F : Type} (C : Transfer.Certificate n F)

/-- The mask marks zeros, whereas the vector records the positive support. -/
def row (f : F) : Profile n := fun i ↦ if C.incident f i then 0 else 1

def targets : Set (Profile n) := Set.range (row C)

lemma outputs_nonempty (p : Fin n → Point) : (outputs p).Nonempty := by
  exact ⟨0, 0, fun _ ↦ le_rfl, fun _ ↦ by simp⟩

lemma outputs_binary (p : Fin n → Point) : outputs p ⊆ binary n := by
  rintro x ⟨A, _, he⟩
  refine ⟨fun i ↦ decide (0 < A (p i)), funext (fun i ↦ ?_)⟩
  simp [he i]

lemma targets_binary : targets C ⊆ binary n := by
  rintro _ ⟨f, rfl⟩
  refine ⟨fun i ↦ !(C.incident f i), funext (fun i ↦ ?_)⟩
  cases h : C.incident f i <;> simp [row, h]

private def embed : Point →ᵃ[ℝ] Vec where
  toFun := hom
  linear :=
    { toFun := fun x ↦ Fin.cons 0 x
      map_add' := by
        intro x y
        funext k
        cases k using Fin.cases <;> simp
      map_smul' := by
        intro a x
        funext k
        cases k using Fin.cases <;> simp }
  map_vadd' := by
    intro x y
    change hom (y + x) = Fin.cons 0 y + hom x
    funext k
    cases k using Fin.cases <;> simp [hom]

private def homogeneous (A : Point →ᵃ[ℝ] ℝ) : Form :=
  A.linear.comp (LinearMap.pi (fun i ↦ LinearMap.proj i.succ)) +
    A 0 • LinearMap.proj (0 : Fin 5)

private lemma homogeneous_eval (A : Point →ᵃ[ℝ] ℝ) (x : Point) :
    homogeneous A (hom x) = A x := by
  change A.linear x + A 0 * 1 = _
  rw [mul_one]
  simpa only [vadd_eq_add, add_zero] using (A.map_vadd 0 x).symm

/-- Affine support membership is exactly the prescribed homogeneous test. -/
theorem row_mem_iff (p : Fin n → Point) (f : F) :
    row C f ∈ outputs p ↔
      ∃ a : Form, ∀ i, if C.incident f i then a (hom (p i)) = 0 else 0 < a (hom (p i)) := by
  constructor
  · rintro ⟨A, hn, he⟩
    refine ⟨homogeneous A, fun i ↦ ?_⟩
    rw [homogeneous_eval]
    have hx := he i
    split
    · next hi =>
        by_contra hne
        have hp := lt_of_le_of_ne (hn i) (Ne.symm hne)
        simp [row, hi, hp] at hx
    · next hi =>
        by_contra hnp
        simp [row, hi, hnp] at hx
  · rintro ⟨a, ha⟩
    refine ⟨a.toAffineMap.comp embed, ?_, ?_⟩
    · intro i
      change 0 ≤ a (hom (p i))
      specialize ha i
      split at ha
      · exact ha.ge
      · exact ha.le
    · intro i
      change row C f i = if 0 < a (hom (p i)) then 1 else 0
      specialize ha i
      cases hi : C.incident f i <;> simp [hi] at ha <;> simp [row, hi, ha]

/-- The form can depend on the requested support, but the labelled points cannot. -/
theorem cover_iff (p : Fin n → Point) :
    targets C ⊆ outputs p ↔ ∃ L, C.Realizes p L := by
  constructor
  · intro h
    choose L hL using fun f ↦ (row_mem_iff C p f).mp (h (Set.mem_range_self f))
    exact ⟨L, hL⟩
  · rintro ⟨L, hL⟩ _ ⟨f, rfl⟩
    exact (row_mem_iff C p f).mpr ⟨L f, hL f⟩

theorem single_cover_iff (K : Subfield ℝ) :
    (∃ p, targets C ⊆ strategy n K p) ↔
      ∃ (p : Fin n → Point) (L : F → Form), C.Realizes p L ∧ ∀ i k, p i k ∈ K := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨L, hL⟩ := (cover_iff C p.val).mp hp
    exact ⟨p.val, L, hL, p.property⟩
  · rintro ⟨p, L, hL, hp⟩
    exact ⟨⟨p, hp⟩, (cover_iff C p).mpr ⟨L, hL⟩⟩

end Fourteen.Menu
