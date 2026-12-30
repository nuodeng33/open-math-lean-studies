import IsoSupportFiltration
import IsoSupportTorsion
import TridentLayers

/-! The filtered argument for ordinary Chern characters.
    Hypotheses on characters are tested on reduced integral closed subschemes only. -/

open AlgebraicGeometry Order
open scoped TensorProduct
noncomputable section
namespace IsoSupport
universe u v w

variable {X : Scheme.{u}} {K : Type v} [AddCommGroup K] {B : Type w} [AddCommGroup B]
  {κ : X.Modules → K} {ch : ℕ → K →+ B}

/-- Rational Chow groups are embedded in the common target B. The first two
    identities are the componentwise assertions for a single structure sheaf.
    Only components below degree three need to be separated in B. -/
structure Comparison (κ : X.Modules → K) (ch : ℕ → K →+ B) where
  includeQ : ∀ i : ℕ, (ℚ ⊗[ℤ] Chow X i) →+ B
  separate : ∀ i < 3, Function.Injective (includeQ i)
  below : ∀ (i : ℕ) (x : X), i < coheight x → ch i (κ (structureOf x)) = 0
  fundamental : ∀ (i : ℕ) (x : Axis X i),
    ch i (κ (structureOf x.1)) = includeQ i
      (rationalize _ (classOf X i (Finsupp.single x 1)))

theorem free_zero (X : Scheme.{u}) : TorsionFree (Chow X 0) := by
  intro n hn a ha
  obtain ⟨z,rfl⟩ := classOf_surjective X 0 a
  rw [← map_nsmul, classOf_eq_zero, relations_zero, AddSubgroup.mem_bot] at ha
  have hz : z = 0 := by
    ext x
    exact torsionFree_of_unique ℤ n hn _ (by
      simpa only [smul_apply, zero_apply] using DFunLike.congr_fun ha x)
  rw [hz, map_zero]

theorem principal_zero (κ : X.Modules → K) : PrincipalStep κ 0 := by
  intro c
  have h := c.generic
  simp at h

namespace Comparison
variable (C : Comparison κ ch)

def rat (i : ℕ) : Chow X i →+ B := (C.includeQ i).comp (rationalize _)

theorem injective_rat (i : ℕ) (hi : i < 3) (hf : TorsionFree (Chow X i)) :
    Function.Injective (C.rat i) := (C.separate i hi).comp (rationalize_injective hf)

theorem realize_ch (i : ℕ) (z : Cycle X i) :
    C.rat i (classOf X i z) = ch i (realize κ i z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]
  | single x n =>
    have he : Finsupp.single x n = n • Finsupp.single x (1 : ℤ) := by
      rw [Finsupp.smul_single]
      simp
    rw [he, map_zsmul, map_zsmul, map_zsmul, map_zsmul, realize_single, one_smul]
    exact congrArg (n • ·) (C.fundamental i x).symm

include C in
theorem vanishes (i : ℕ) {k : K} (h : k ∈ F κ (i+1)) : ch i k = 0 := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    have he := (supported_structure x _).mp hx
    rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top _)] at he
    exact C.below i x he
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add, h, k, zero_add]
  | neg _ _ h => rw [map_neg, h, neg_zero]

theorem head (i : ℕ) {k : K} (h : k ∈ F κ i) :
    ∃ z : Cycle X i, k - realize κ i z ∈ F κ (i+1) ∧
      C.rat i (classOf X i z) = ch i k := by
  obtain ⟨z,hz⟩ := represent κ i h
  have hch := C.vanishes i hz
  rw [map_sub, sub_eq_zero] at hch
  exact ⟨z, hz, (C.realize_ch i z).trans hch.symm⟩

theorem next_of_class_zero (i : ℕ) (p : PrincipalStep κ i)
    {k : K} {z : Cycle X i} (hz : k - realize κ i z ∈ F κ (i+1))
    (h : classOf X i z = 0) : k ∈ F κ (i+1) := by
  have e := (F κ (i+1)).add_mem hz (realize_rel κ i p h)
  rwa [sub_add_cancel] at e

/-- The Trident interface is now a theorem for the structure-sheaf
    filtration, conditional on principal-divisor compatibility and generation. -/
def toLayers (full : ∀ k, k ∈ F κ 0) (p : ∀ i, PrincipalStep κ i) :
    Cross.Layers K B (Chow X) where
  F i k := k ∈ F κ i
  ch i k := ch i k
  rat i z := C.rat i z
  rat_zero i := map_zero _
  full := full
  head i k hk := by
    obtain ⟨z,hz,he⟩ := C.head i hk
    exact ⟨classOf X i z, he, next_of_class_zero i (p i) hz⟩

include C in
theorem ascend (i : ℕ) (hi : i < 3) (p : PrincipalStep κ i)
    (hf : TorsionFree (Chow X i)) {k : K} (hk : k ∈ F κ i) (h : ch i k = 0) :
    k ∈ F κ (i+1) := by
  obtain ⟨z,hz,he⟩ := C.head i hk
  exact next_of_class_zero i p hz (C.injective_rat i hi hf
    (he.trans (h.trans (map_zero _).symm)))

/-- The degree-three route needs neither a relation calculation in degree three
    nor a torsion hypothesis in that degree. The witness is an integral cycle. -/
theorem three (k : K) (start : k ∈ F κ 0) (p₁ : PrincipalStep κ 1)
    (p₂ : PrincipalStep κ 2) (free₁ : TorsionFree (Chow X 1))
    (free₂ : TorsionFree (Chow X 2)) (low : ∀ i < 3, ch i k = 0) :
    k ∈ F κ 3 ∧ ∃ z : Cycle X 3, k - realize κ 3 z ∈ F κ 4 ∧
      C.rat 3 (classOf X 3 z) = ch 3 k := by
  have h₁ := C.ascend 0 (by decide) (principal_zero κ) (free_zero X) start (low 0 (by decide))
  have h₂ := C.ascend 1 (by decide) p₁ free₁ h₁ (low 1 (by decide))
  have h₃ := C.ascend 2 (by decide) p₂ free₂ h₂ (low 2 (by decide))
  exact ⟨h₃, C.head 3 h₃⟩

end Comparison
end IsoSupport
