import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Exact.Basic

/-! Integral-to-rational comparison and a cochain proof of the finite-coefficient
    vanishing used in the codimension-two argument. -/

open scoped TensorProduct nonZeroDivisors
noncomputable section
namespace IsoSupport

def rationalize (M : Type*) [AddCommGroup M] : M →+ (ℚ ⊗[ℤ] M) :=
  (TensorProduct.mk ℤ ℚ M 1).toAddMonoidHom

variable {M : Type*} [AddCommGroup M]

def TorsionFree (M : Type*) [AddCommGroup M] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x : M, n • x = 0 → x = 0

theorem torsionFree_of_primes
    (h : ∀ p : ℕ, p.Prime → ∀ x : M, p • x = 0 → x = 0) : TorsionFree M := by
  unfold TorsionFree
  apply induction_on_primes
  · exact fun hz => (hz rfl).elim
  · simp
  · intro p n hp ih hn x hx
    rw [mul_smul] at hx
    exact ih (right_ne_zero_of_mul hn) x (h p hp _ hx)

theorem torsionFree_of_injection {N : Type*} [AddCommGroup N]
    (e : M →+ N) (he : Function.Injective e) (hf : TorsionFree N) : TorsionFree M := by
  intro n hn x hx
  apply he
  rw [map_zero]
  exact hf n hn _ (by rw [← map_nsmul, hx, map_zero])

theorem torsionFree_of_unique (M : Type*) [AddCommGroup M] [IsAddTorsionFree M] :
    TorsionFree M := fun _ hn _ hx => eq_of_nsmul_eq_nsmul_of_addCommute hn (add_comm _ _) (hx.trans (smul_zero _).symm)

theorem rationalize_injective (h : TorsionFree M) : Function.Injective (rationalize M) := by
  intro x y he
  have hs : (TensorProduct.mk ℤ ℚ M 1) (x - y) = (TensorProduct.mk ℤ ℚ M 1) 0 := by
    change rationalize M (x - y) = rationalize M 0
    rw [map_sub, he, sub_self, map_zero]
  obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_iff_exists ℤ⁰ _).mp hs
  rw [smul_zero, Submonoid.smul_def] at ha
  exact sub_eq_zero.mp (h _ (Int.natAbs_ne_zero.mpr (nonZeroDivisors.coe_ne_zero a))
    _ (natAbs_nsmul_eq_zero.mpr ha))

section Cochains
variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  (d₂ : A →+ B) (d₃ : B →+ C) (d₄ : C →+ D)

def multiples (M : Type*) [AddCommGroup M] (n : ℕ) : AddSubgroup M :=
  (n • AddMonoidHom.id M).range

def closedMod (d : B →+ C) (n : ℕ) : AddSubgroup B :=
  (multiples C n).comap d

def exactMod (d : A →+ B) (n : ℕ) : AddSubgroup B := d.range ⊔ multiples B n

abbrev H3Mod (n : ℕ) :=
  closedMod d₃ n ⧸ (exactMod d₂ n).comap (closedMod d₃ n).subtype

/-- Integral H⁴. -/
abbrev H4 := d₄.ker ⧸ d₃.range.comap d₄.ker.subtype

/-- A cocycle modulo n lifts to an integral cochain b with d₃ b = n c.
    Torsion-freeness in degree four makes c a coboundary, after which
    exactness in degree three finishes the lift. -/
theorem lift_mod (h₃ : Function.Exact d₂ d₃) (h₄ : ∀ b, d₄ (d₃ b) = 0)
    (free : TorsionFree (H4 d₃ d₄)) (top : TorsionFree D) (n : ℕ) (hn : n ≠ 0)
    (b : B) (c : C) (hc : n • c = d₃ b) :
    ∃ a : A, ∃ b' : B, b = d₂ a + n • b' := by
  have h : c ∈ d₄.ker := top n hn _ (by rw [← map_nsmul, hc, h₄])
  let q := QuotientAddGroup.mk' (d₃.range.comap d₄.ker.subtype)
  have hq : q ⟨c,h⟩ = 0 := by
    apply free n hn
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨b, hc.symm⟩
  obtain ⟨b',hb'⟩ : c ∈ d₃.range := (QuotientAddGroup.eq_zero_iff (N := d₃.range.comap d₄.ker.subtype) ⟨c,h⟩).mp hq
  have hz : d₃ (b - n • b') = 0 := by rw [map_sub, map_nsmul, hb', hc, sub_self]
  obtain ⟨a,ha⟩ := (h₃ _).mp hz
  exact ⟨a,b', by rw [ha, sub_add_cancel]⟩

theorem mod_zero (h₃ : Function.Exact d₂ d₃) (h₄ : ∀ b, d₄ (d₃ b) = 0)
    (free : TorsionFree (H4 d₃ d₄)) (top : TorsionFree D) (n : ℕ) (hn : n ≠ 0)
    (x : H3Mod d₂ d₃ n) : x = 0 := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨c,hc⟩ := b.2
  obtain ⟨a,b',he⟩ := lift_mod d₂ d₃ d₄ h₃ h₄ free top n hn b.1 c hc
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change b.1 ∈ exactMod d₂ n
  rw [he]
  exact (exactMod d₂ n).add_mem
    (show d₂ a ∈ exactMod d₂ n from le_sup_left (a := d₂.range) ⟨a,rfl⟩)
    (show n • b' ∈ exactMod d₂ n from le_sup_right (b := multiples B n) ⟨b',rfl⟩)

/-- Prime-by-prime torsion detection. Only p-torsion is required, and
    each detected class need only come from some finite coefficient level. -/
theorem torsionFree_from_finite_levels (h₃ : Function.Exact d₂ d₃)
    (h₄ : ∀ b, d₄ (d₃ b) = 0) (free : TorsionFree (H4 d₃ d₄)) (top : TorsionFree D)
    {E : ℕ → Type*} [∀ p, AddCommGroup (E p)]
    (detect : ∀ p : ℕ, p.Prime → {x : M // p • x = 0} → E p)
    (bloch : ∀ (p : ℕ) (hp : p.Prime), Function.Injective (detect p hp))
    (finiteLevel : ∀ (p : ℕ) (hp : p.Prime) x,
      ∃ (n : ℕ), n ≠ 0 ∧ ∃ (f : H3Mod d₂ d₃ n →+ E p), ∃ y, f y = detect p hp x) :
    TorsionFree M := by
  apply torsionFree_of_primes
  intro p hp x hx
  have vanish : ∀ z, detect p hp z = 0 := by
    intro z
    obtain ⟨n,hn,f,y,hy⟩ := finiteLevel p hp z
    rw [← hy, mod_zero d₂ d₃ d₄ h₃ h₄ free top n hn y, map_zero]
  exact congrArg Subtype.val (bloch p hp
    ((vanish ⟨x,hx⟩).trans (vanish ⟨0,smul_zero p⟩).symm))

end Cochains
end IsoSupport
