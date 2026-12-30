import IsoSupportCoherent
import IsoSupportFiltration
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The Grothendieck group presented by actual sheaves and short exact sequences.
    For a locally Noetherian scheme the generators use the affine finite-module
    description of coherence. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace IsoSupport
universe u v
variable {X : Scheme.{u}} {K : Type v} [AddCommGroup K]

abbrev Coh (X : Scheme.{u}) := {M : X.Modules // Coherent M}

def SES (L M N : X.Modules) : Prop :=
  ∃ (f : L ⟶ M) (g : M ⟶ N) (e : f ≫ g = 0), (ShortComplex.mk f g e).ShortExact

abbrev Words (X : Scheme.{u}) := Coh X →₀ ℤ

def word (M : Coh X) : Words X := Finsupp.single M 1

def exactRelations (X : Scheme.{u}) : Set (Words X) :=
  {w | (∃ M : Coh X, IsZero M.1 ∧ word M = w) ∨
    (∃ L M : Coh X, Nonempty (L.1 ≅ M.1) ∧ word L - word M = w) ∨
    (∃ L M N : Coh X, SES L.1 M.1 N.1 ∧ word M - (word L + word N) = w)}

def exactSubgroup (X : Scheme.{u}) := AddSubgroup.closure (exactRelations X)

abbrev GZero (X : Scheme.{u}) := Words X ⧸ exactSubgroup X

def virtual (X : Scheme.{u}) : Words X →+ GZero X :=
  QuotientAddGroup.mk' (exactSubgroup X)

open scoped Classical in
/-- The extension by zero outside the generating type is only for using the
    uniform sheaf-indexed interface. -/
def kClass (M : X.Modules) : GZero X :=
  if hm : Coherent M then virtual X (word ⟨M,hm⟩) else 0

theorem kClass_apply (M : X.Modules) (hm : Coherent M) :
    kClass M = virtual X (word ⟨M,hm⟩) := by simp [kClass, hm]

theorem virtual_zero (w : Words X) (h : w ∈ exactRelations X) : virtual X w = 0 :=
  (QuotientAddGroup.eq_zero_iff w).mpr (AddSubgroup.subset_closure h)

structure Additive (κ : X.Modules → K) : Prop where
  zero : ∀ M, Coherent M → IsZero M → κ M = 0
  iso : ∀ L M, Coherent L → Coherent M → (L ≅ M) → κ L = κ M
  sum : ∀ L M N, Coherent L → Coherent M → Coherent N → SES L M N → κ M = κ L + κ N

theorem additive_kClass (X : Scheme.{u}) : Additive (kClass (X := X)) where
  zero M hm e := by
    rw [kClass_apply M hm]
    exact virtual_zero _ (.inl ⟨_,e,rfl⟩)
  iso L M hl hm e := by
    rw [kClass_apply L hl, kClass_apply M hm, ← sub_eq_zero, ← map_sub]
    exact virtual_zero _ (.inr (.inl ⟨_,_,⟨e⟩,rfl⟩))
  sum L M N hl hm hn e := by
    rw [kClass_apply L hl, kClass_apply M hm, kClass_apply N hn,
      ← map_add, ← sub_eq_zero, ← map_sub]
    exact virtual_zero _ (.inr (.inr ⟨_,_,_,e,rfl⟩))

variable (κ : X.Modules → K)

def sumWords : Words X →+ K := Finsupp.liftAddHom fun M => zmultiplesHom K (κ M.1)

@[simp] theorem sumWords_word (M : Coh X) : sumWords κ (word M) = κ M.1 := by
  change Finsupp.liftAddHom (fun N : Coh X => zmultiplesHom K (κ N.1)) (Finsupp.single M 1) = _
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]

theorem kills_exact (h : Additive κ) : exactSubgroup X ≤ (sumWords κ).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ (⟨M,e,rfl⟩ | ⟨L,M,⟨e⟩,rfl⟩ | ⟨L,M,N,e,rfl⟩)
  · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, sumWords_word, h.zero _ M.2 e]
  · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sumWords_word,
      sumWords_word, h.iso _ _ L.2 M.2 e, sub_self]
  · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, sumWords_word,
      sumWords_word, sumWords_word, h.sum _ _ _ L.2 M.2 N.2 e, sub_self]

def descend (h : Additive κ) : GZero X →+ K :=
  QuotientAddGroup.lift _ (sumWords κ) (kills_exact κ h)

theorem descend_class (h : Additive κ) (M : X.Modules) (hm : Coherent M) :
    descend κ h (kClass M) = κ M := by
  rw [kClass_apply M hm]
  exact sumWords_word κ ⟨M,hm⟩

/-- The usual support filtration defined with all coherent modules. -/
def coherentF (i : ℕ) : AddSubgroup K :=
  AddSubgroup.closure {k | ∃ M : X.Modules, Coherent M ∧ supported M i ∧ κ M = k}

theorem F_le_coherentF (i : ℕ) : F κ i ≤ coherentF κ i := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  exact AddSubgroup.subset_closure ⟨_, coherent_structure x, hx, rfl⟩

theorem coherent_mem (M : X.Modules) (hm : Coherent M) : κ M ∈ coherentF κ 0 :=
  AddSubgroup.subset_closure ⟨_,hm,fun _ _ => by simp,rfl⟩

theorem in_zero_of_surj (h : Additive κ) (hs : Function.Surjective (descend κ h))
    (k : K) : k ∈ coherentF κ 0 := by
  obtain ⟨t, rfl⟩ := hs k
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective _ t
  change sumWords κ w ∈ coherentF κ 0
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact (coherentF κ 0).zero_mem
  | add _ _ a b => rw [map_add]; exact (coherentF κ 0).add_mem a b
  | single M n =>
    have he : sumWords κ (Finsupp.single M n) = n • κ M.1 :=
      Finsupp.liftAddHom_apply_single _ _ _
    rw [he]
    exact (coherentF κ 0).zsmul_mem (coherent_mem κ M.1 M.2) n

theorem coherentF_full (k : GZero X) : k ∈ coherentF kClass 0 := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective _ k
  change virtual X w ∈ coherentF kClass 0
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact (coherentF kClass 0).zero_mem
  | add _ _ a b => rw [map_add]; exact (coherentF kClass 0).add_mem a b
  | single M n =>
    have he : Finsupp.single M n = n • word M := by
      rw [word, Finsupp.smul_single]; simp
    rw [he, map_zsmul, ← kClass_apply M.1 M.2]
    exact (coherentF kClass 0).zsmul_mem (coherent_mem kClass M.1 M.2) n

end IsoSupport
