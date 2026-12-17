module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Split off a certified irreducible summand and recognize a character
of norm one without postulating any character table. -/
namespace MAIS.O5Regular
noncomputable section
open CategoryTheory LinearMap
variable {G : Type} [Group G] [Fintype G]
variable {V W : FDRep ℂ G}

omit [Fintype G] in
private theorem hom_comm (f : W ⟶ V) (g : G) (x : W) :
    f.hom.hom.hom (W.ρ g x) = V.ρ g (f.hom.hom.hom x) :=
  DFunLike.congr_fun (congrArg (fun e => e.hom.hom) (f.comm g)) x

/-- Averaging a linear retraction of a mono. -/
private theorem mono_split (f : W ⟶ V) [Mono f] : ∃ g : V ⟶ W, f ≫ g = 𝟙 W := by
  have hf : Function.Injective f.hom.hom.hom :=
    (Rep.mono_iff_injective ((forget₂ (FDRep ℂ G) (Rep ℂ G)).map f)).mp inferInstance
  obtain ⟨b,hb⟩ := f.hom.hom.hom.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  let t := (Fintype.card G : ℂ)⁻¹
  let L : V →ₗ[ℂ] W := t • ∑ g : G, W.ρ g⁻¹ ∘ₗ b ∘ₗ V.ρ g
  have he (x : V) : L x = t • ∑ g : G, W.ρ g⁻¹ (b (V.ρ g x)) := by
    simp only [L,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply]
  have hc (a : G) (x : V) : L (V.ρ a x) = W.ρ a (L x) := by
    rw [he,he,map_smul,map_sum]
    congr 1
    refine Fintype.sum_bijective (· * a) (Group.mulRight_bijective a) _ _ fun g => ?_
    simp only [mul_inv_rev,← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel_left]
  refine ⟨⟨FGModuleCat.ofHom L,fun a => FGModuleCat.hom_ext (LinearMap.ext (hc a))⟩,?_⟩
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change L (f.hom.hom.hom x) = x
  have hb' (z : W) : b (f.hom.hom.hom z) = z := DFunLike.congr_fun hb z
  have hr (g : G) : W.ρ g⁻¹ (b (V.ρ g (f.hom.hom.hom x))) = x := by
    rw [← hom_comm f,hb',← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
    rfl
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [he]
  simp only [hr, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    t,inv_mul_cancel₀ hn,one_smul]

def charPair (φ ψ : G → ℂ) := (Fintype.card G : ℂ)⁻¹ * ∑ g, φ g * ψ g⁻¹

theorem charPair_rank (V W : FDRep ℂ G) :
    charPair V.character W.character = (Module.finrank ℂ (W ⟶ V) : ℂ) := by
  let : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [charPair, Nat.card_eq_fintype_card] using
    FDRep.scalar_product_char_eq_finrank_equivariant W V

theorem norm_one_simple (V : FDRep ℂ G)
    (h : charPair V.character V.character = 1) : Simple V := by
  rw [charPair_rank] at h
  have hd : Module.finrank ℂ (V ⟶ V) = 1 := by exact_mod_cast h
  have : Nontrivial (V ⟶ V) := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ (V ⟶ V))
  have hi : 𝟙 V ≠ 0 := by
    intro H
    obtain ⟨f,hf⟩ := exists_ne (0 : V ⟶ V)
    exact hf (by rw [← Category.id_comp f,H,Limits.zero_comp])
  constructor
  intro W f hf
  constructor
  · intro i h0
    apply hi
    exact (IsIso.inv_hom_id f).symm.trans ((congrArg (fun q => inv f ≫ q) h0).trans Limits.comp_zero)
  · intro hn
    obtain ⟨g,hg⟩ := mono_split f
    obtain ⟨c,he⟩ := (finrank_eq_one_iff_of_ne_zero' (K:=ℂ) (𝟙 V) hi).mp hd (g ≫ f)
    have hs : c • f = f := by
      have hl := congrArg (fun t : V ⟶ V => f ≫ t) he
      simpa only [Linear.comp_smul,Category.comp_id,← Category.assoc,hg,Category.id_comp] using hl
    have hc : c = 1 := smul_left_injective ℂ hn (hs.trans (one_smul ℂ f).symm)
    rw [hc,one_smul] at he
    exact ⟨⟨g,hg,he.symm⟩⟩


/-- Remove an irreducible summand detected by its character pairing. -/
theorem peel (V W : FDRep ℂ G) [Simple W]
    (h : charPair V.character W.character ≠ 0) :
    ∃ Z : FDRep ℂ G, Z.character = V.character - W.character := by
  rw [charPair_rank] at h
  have hn : Module.finrank ℂ (W ⟶ V) ≠ 0 := by exact_mod_cast h
  have : Nontrivial (W ⟶ V) := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨f,hf⟩ := exists_ne (0 : W ⟶ V)
  have : Mono f := mono_of_ne_zero_from_simple hf
  obtain ⟨g,hg⟩ := mono_split f
  let F : W →ₗ[ℂ] V := f.hom.hom.hom
  let D : V →ₗ[ℂ] W := g.hom.hom.hom
  have hF (a : G) (x : W) : F (W.ρ a x) = V.ρ a (F x) := hom_comm f a x
  have hD (a : G) (x : V) : D (V.ρ a x) = W.ρ a (D x) := hom_comm g a x
  have hg' (x : W) : D (F x) = x :=
    DFunLike.congr_fun (congrArg (fun e => e.hom.hom.hom) hg) x
  let K : Submodule ℂ V := LinearMap.ker D
  have hc (a : G) (x : V) (hx : x ∈ K) : V.ρ a x ∈ K := by
    change D x = 0 at hx
    change D (V.ρ a x) = 0
    rw [hD,hx,map_zero]
  let ρ : Representation ℂ G K := {
    toFun := fun a => (V.ρ a).restrict (hc a)
    map_one' := by ext; simp
    map_mul' := by intro a b; ext; simp }
  let B : V →ₗ[ℂ] V := LinearMap.id - F ∘ₗ D
  let p : V →ₗ[ℂ] K := B.codRestrict K (fun x => by
    change D (x - F (D x)) = 0
    rw [map_sub,hg',sub_self])
  refine ⟨FDRep.of ρ,?_⟩
  funext a
  change LinearMap.trace ℂ K (ρ a) = LinearMap.trace ℂ V (V.ρ a) - LinearMap.trace ℂ W (W.ρ a)
  have hr : ρ a = p ∘ₗ (V.ρ a ∘ₗ K.subtype) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change V.ρ a x = V.ρ a x - F (D (V.ρ a x))
    have he : D (V.ρ a x) = 0 := hc a x x.property
    rw [he,map_zero,sub_zero]
  have h₁ : (V.ρ a ∘ₗ K.subtype) ∘ₗ p = V.ρ a - (V.ρ a ∘ₗ F) ∘ₗ D := by
    apply LinearMap.ext
    intro x
    exact map_sub (V.ρ a) x (F (D x))
  have h₂ : D ∘ₗ (V.ρ a ∘ₗ F) = W.ρ a := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← hF,hg']
  rw [hr,trace_comp_comm',h₁,map_sub,trace_comp_comm' D,h₂]

#print axioms norm_one_simple
#print axioms peel
end
end MAIS.O5Regular
