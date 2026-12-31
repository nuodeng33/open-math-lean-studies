import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Abstract top products of the displayed primitive letters. Distinct slots
are tested on complementary basis labels. Repeated slots are evaluated by
inserting a polarisation into a lower odd contraction. -/
namespace ParityCup

abbrev Pick (n r : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard r)
abbrev Cell (n r : ℕ) := Pick n r × Pick n r

variable {n r : ℕ} {M : Type*} [AddCommGroup M]
variable {J : Type*} [Fintype J]

def Apart (a b : Pick n r) : Prop :=
  Disjoint (a.val : Finset (Fin n)) (b.val : Finset (Fin n))ᶜ

theorem apart_iff (a b : Pick n r) : Apart a b ↔ a = b := by
  constructor
  · intro h
    have sub : a.val ⊆ b.val := by
      intro x hx
      by_contra hn
      exact Finset.disjoint_left.mp h hx (Finset.mem_compl.mpr hn)
    have ha := (Finset.mem_powersetCard.mp a.property).2
    have hb := (Finset.mem_powersetCard.mp b.property).2
    exact Subtype.ext (Finset.eq_of_subset_of_card_le sub (ha.trans hb.symm).ge)
  · rintro rfl
    exact Finset.disjoint_left.mpr (fun _ hx hy ↦ (Finset.mem_compl.mp hy) hx)

def read (φ : Cell n r → Cell n r → J → M →+ ℤ) (h : M) (x y : Cell n r) : ℤ :=
  ∑ j, φ x y j h

def DistinctTest (φ : Cell n r → Cell n r → J → M →+ ℤ) (h : M) : Prop :=
  ∀ x y, Apart x.1 y.1 →
    ((Apart x.2 y.2 → (read φ h x y : ZMod 2) = 1) ∧
    (¬Apart x.2 y.2 → (read φ h x y : ZMod 2) = 0))

def LowerOdd (φ : Cell n r → Cell n r → J → M →+ ℤ) (h u : M) : Prop :=
  ∀ x y, ¬Apart x.1 y.1 → ∀ j,
    φ x y j h = 0 ∨ φ x y j (h - u - u) = 0

theorem one_even (l : M →+ ℤ) (h u : M)
    (hl : l h = 0 ∨ l (h - u - u) = 0) : (l h : ZMod 2) = 0 := by
  rcases hl with a | b
  · exact a ▸ (by simp : ((0:ℤ) : ZMod 2) = 0)
  · rw [map_sub,map_sub] at b
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨l u,by simp only [Nat.cast_ofNat]; omega⟩

theorem off_zero {φ : Cell n r → Cell n r → J → M →+ ℤ} {h u : M}
    (lo : LowerOdd φ h u) (x y : Cell n r) (hs : ¬Apart x.1 y.1) :
    (read φ h x y : ZMod 2) = 0 := by
  rw [read,Int.cast_sum]
  exact Finset.sum_eq_zero (fun j _ ↦ one_even _ h u (lo x y hs j))

theorem matrix_mod_two {φ : Cell n r → Cell n r → J → M →+ ℤ} {h u : M}
    (lo : LowerOdd φ h u) (hi : DistinctTest φ h) :
    (Int.castRingHom (ZMod 2)).mapMatrix (Matrix.of (read φ h)) = 1 := by
  ext x y
  rw [Matrix.one_apply]
  change (read φ h x y : ZMod 2) = _
  by_cases h1 : Apart x.1 y.1
  · by_cases h2 : Apart x.2 y.2
    · rw [ite_eq_left (Prod.ext ((apart_iff ..).mp h1) ((apart_iff ..).mp h2))]
      exact (hi x y h1).1 h2
    · have ne : x ≠ y := fun e ↦ h2 ((apart_iff ..).mpr (congrArg Prod.snd e))
      rw [ite_eq_right ne]
      exact (hi x y h1).2 h2
  · have ne : x ≠ y := fun e ↦ h1 ((apart_iff ..).mpr (congrArg Prod.fst e))
    rw [ite_eq_right ne]
    exact off_zero lo x y h1

theorem determinant {φ : Cell n r → Cell n r → J → M →+ ℤ} {h u : M}
    (lo : LowerOdd φ h u) (hi : DistinctTest φ h) :
    ((Matrix.of (read φ h)).det : ZMod 2) = 1 := by
  rw [← Int.coe_castRingHom, RingHom.map_det, matrix_mod_two lo hi, Matrix.det_one]

end ParityCup