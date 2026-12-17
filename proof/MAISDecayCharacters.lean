module

public import MAISDecayNear
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! The actual finite collection of nontrivial complex irreducible
characters and their conjugate classes, not a list of candidate probes. -/
namespace MAIS.Decay
noncomputable section
open CategoryTheory Set

variable {G : Type} [Group G]

def irreducibles (G : Type) [Group G] : Set (G → ℂ) :=
  {φ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = φ}

open scoped Classical in
def conjugateClass (φ : G → ℂ) : Finset (G → ℂ) := {φ,star φ}

def characterClasses (G : Type) [Group G] : Set (Finset (G → ℂ)) :=
  conjugateClass '' {φ ∈ irreducibles G | φ ≠ 1}

variable {χ : G → ℝ}

theorem IsSign.one_val (s : IsSign χ) : χ 1 = 1 := by
  obtain ⟨a,ha⟩ := s.neg
  have t := s.mul 1 a
  rw [one_mul,ha] at t
  linarith

theorem IsSign.inv_val (s : IsSign χ) (a : G) : χ a⁻¹ = χ a := by
  have t := s.mul a a⁻¹
  rw [mul_inv_cancel,s.one_val] at t
  rcases s.sign a with h|h <;> rw [h] at t ⊢ <;> linarith

theorem IsSign.kernel (s : IsSign χ) :
    ∃ H : Subgroup G, H.index = 2 ∧ ∀ a, a ∈ H ↔ χ a = 1 := by
  let H : Subgroup G := {
    carrier := {a | χ a = 1}
    one_mem' := s.one_val
    mul_mem' := fun {x y} hx hy => (s.mul x y).trans (by
      change χ x = 1 at hx
      change χ y = 1 at hy
      rw [hx,hy,mul_one])
    inv_mem' := fun {x} hx => (s.inv_val x).trans hx }
  obtain ⟨a,ha⟩ := s.neg
  refine ⟨H, Subgroup.index_eq_two_iff.mpr ⟨a,fun b => ?_⟩,fun _ => Iff.rfl⟩
  change Xor (χ (b*a) = 1) (χ b = 1)
  rw [xor_iff_iff_not,s.mul,ha]
  rcases s.sign b with h|h <;> norm_num [h]

theorem IsSign.eq_of_unique_kernel (s : IsSign χ) {φ : G → ℝ} (u : IsSign φ)
    (h : ∃! H : Subgroup G, H.index = 2) : φ = χ := by
  obtain ⟨H,hH,hχ⟩ := s.kernel
  obtain ⟨K,hK,hφ⟩ := u.kernel
  rw [h.unique hK hH] at hφ
  funext a
  have he := (hφ a).symm.trans (hχ a)
  have hu := u.sign a
  have hs := s.sign a
  grind

def signC (χ : G → ℝ) : G → ℂ := fun a => χ a

theorem IsSign.simple (s : IsSign χ) : signC χ ∈ irreducibles G := by
  let ρ : Representation ℂ G ℂ := {
    toFun := fun a => (χ a : ℂ) • (1 : Module.End ℂ ℂ)
    map_one' := by simp [s.one_val]
    map_mul' := by
      intro a b
      apply LinearMap.ext
      intro z
      simp only [Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
        s.mul,Complex.ofReal_mul,smul_eq_mul,mul_assoc] }
  let V := FDRep.of ρ
  let U := forget₂ (FDRep ℂ G) (Rep ℂ G)
  let F := U ⋙ (forget₂ (Rep ℂ G) (ModuleCat ℂ))
  haveI : Simple (F.obj V) := inferInstanceAs (Simple (ModuleCat.of ℂ ℂ))
  refine ⟨V,⟨?_⟩,?_⟩
  · intro W f hf
    have hiff : IsIso (F.map f) ↔ F.map f ≠ 0 := Simple.mono_isIso_iff_nonzero _
    rw [ne_eq,F.map_eq_zero_iff] at hiff
    refine ⟨fun _ => hiff.mp (F.map_isIso f), fun hn => ?_⟩
    let M := forget₂ (Rep ℂ G) (ModuleCat ℂ)
    haveI : IsIso (M.map (U.map f)) := hiff.mpr hn
    haveI : IsIso (U.map f) := isIso_of_reflects_iso (U.map f) M
    exact isIso_of_reflects_iso f U
  · funext a
    change LinearMap.trace ℂ ℂ ((χ a : ℂ) • (1 : Module.End ℂ ℂ)) = _
    simp [LinearMap.trace_one,signC]

theorem IsSign.sign_class (s : IsSign χ) : {signC χ} ∈ characterClasses G := by
  classical
  refine ⟨signC χ,⟨s.simple,?_⟩,?_⟩
  · obtain ⟨a,ha⟩ := s.neg
    intro h
    have he := congrFun h a
    norm_num [signC,ha] at he
  · have he : star (signC χ) = signC χ := by ext; simp [signC]
    simp [conjugateClass,he]

variable [Fintype G]

theorem char_orth {φ ψ : G → ℂ} (hφ : φ ∈ irreducibles G)
    (hψ : ψ ∈ irreducibles G) :
    (Fintype.card G : ℂ)⁻¹ * ∑ a, φ a * ψ a⁻¹ =
      if φ = ψ then 1 else 0 := by
  classical
  letI : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨V,hV,rfl⟩ := hφ
  obtain ⟨W,hW,rfl⟩ := hψ
  by_cases he : V.character = W.character
  · rw [if_pos he,he]
    simpa only [Nat.card_eq_fintype_card,Nat.cast_one,Nat.cast_zero,invOf_eq_inv,smul_eq_mul,if_pos (show Nonempty (W ≅ W) from ⟨Iso.refl W⟩)] using
      FDRep.char_orthonormal W W
  · have hn : ¬Nonempty (V ≅ W) := fun ⟨i⟩ => he (FDRep.char_iso i)
    rw [if_neg he]
    simpa only [Nat.card_eq_fintype_card,Nat.cast_one,Nat.cast_zero,invOf_eq_inv,smul_eq_mul,if_neg hn] using FDRep.char_orthonormal V W

theorem finite_characters (G : Type) [Group G] [Fintype G] :
    (irreducibles G).Finite := by
  classical
  have hi : LinearIndependent ℂ (fun i : irreducibles G => i.1) := by
    rw [linearIndependent_iff']
    intro s f hf i hi
    have he : (Fintype.card G : ℂ)⁻¹ *
        ∑ a, (∑ j ∈ s, f j • j.1 : G → ℂ) a * i.1 a⁻¹ = 0 := by
      rw [hf]; simp
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc] at he
    rw [Finset.sum_comm,Finset.mul_sum] at he
    rw [Finset.sum_congr (g := fun j => f j * (if j = i then 1 else 0)) rfl
      (fun j _ => by rw [← Finset.mul_sum,mul_left_comm, char_orth j.property i.property];simp only [Subtype.val_inj])] at he
    simpa [hi] using he
  exact hi.finite

theorem finite_characterClasses (G : Type) [Group G] [Fintype G] :
    (characterClasses G).Finite := by
  unfold characterClasses
  exact ((finite_characters G).subset (show {φ : G → ℂ | φ ∈ irreducibles G ∧ _} ⊆ irreducibles G from fun _ h => h.1)).image conjugateClass

theorem IsSign.orth (s : IsSign χ) {φ : G → ℂ} (hφ : φ ∈ irreducibles G) (h : φ ≠ signC χ) :
    (∑ a, signC χ a * φ a) = 0 := by
  classical
  have he := char_orth hφ s.simple
  rw [if_neg h] at he
  have hn : (Fintype.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← (mul_eq_zero.mp he).resolve_left hn]
  exact Finset.sum_congr rfl fun a _ => by simp [signC,s.inv_val,mul_comm]

#print axioms IsSign.sign_class
#print axioms finite_characterClasses
#print axioms IsSign.orth
end
end MAIS.Decay
