module

public import RankCompetition.NR01.GaleStripe

/-!
The three restrictions span the space of evaluations. A weak alternation is therefore possible only for the zero restriction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice

variable {V W : Submodule ℝ E} {a b c d p q h z : E}

theorem combo_mem {r : Fin 3 → ℝ} (hp : p ∈ V) (hq : q ∈ V) (hh : h ∈ V) :
    combo p q h r ∈ V := by
  rw [combo_apply]
  exact V.add_mem (V.add_mem (V.smul_mem _ hp) (V.smul_mem _ hq)) (V.smul_mem _ hh)

def evaluateThree (W : Submodule ℝ E) (p q h : E) :
    (Fin 3 → ℝ) →ₗ[ℝ] (W →ₗ[ℝ] ℝ) := (restrictTo W).comp (combo p q h)

theorem onto_three {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (f : (Fin 3 → ℝ) →ₗ[ℝ] U) (h : finrank ℝ (Fin 3 → ℝ) = finrank ℝ U)
    (h0 : ∀ r, f r = 0 → r = 0) : Function.Surjective f := by
  have hi : Function.Injective f := by
    intro x y e
    exact sub_eq_zero.mp (h0 _ (by rw [map_sub,e,sub_self]))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f:=f)).mp hi

theorem Stripe.exhausts (s : Stripe p q h a b c d)
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (hp : p ∈ V) (hq : q ∈ V) (hh : h ∈ V)
    (hV : finrank ℝ V = 6) (hW : finrank ℝ W = 6) (hf : Perp V ≤ W)
    (hz : z ∈ V) :
    ∃ r, ∀ x ∈ W, weight (combo p q h r) x = weight z x := by
  let S := V.map (restrictTo W)
  let g : (Fin 3 → ℝ) →ₗ[ℝ] S := (evaluateThree W p q h).codRestrict S fun r =>
    Submodule.mem_map.mpr ⟨_,combo_mem (r:=r) hp hq hh,rfl⟩
  have hg : ∀ r, g r = 0 → r = 0 := by
    intro r hr
    have he : combo p q h r ∈ Perp W :=
      restrict_eq_zero.mp (congrArg Subtype.val hr)
    exact s.zero r (he _ ha).ge (he _ hb).le (he _ hc).ge (he _ hd).le
  have hr : finrank ℝ (Fin 3 → ℝ) = finrank ℝ S := by
    rw [finrank_pi,Fintype.card_fin,plane_rank hV hW hf]
  have hs : Function.Surjective g := by
    exact onto_three (U:=↥S) g hr hg
  obtain ⟨r,hr⟩ := hs ⟨_,Submodule.mem_map.mpr ⟨z,hz,rfl⟩⟩
  exact ⟨r,fun x hx => DFunLike.congr_fun
    (show restrictTo W (combo p q h r) = restrictTo W z from congrArg Subtype.val hr) ⟨x,hx⟩⟩

theorem Stripe.no_alternation (s : Stripe p q h a b c d)
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (hp : p ∈ V) (hq : q ∈ V) (hh : h ∈ V)
    (hV : finrank ℝ V = 6) (hW : finrank ℝ W = 6) (hf : Perp V ≤ W)
    (hg : General W) (hz : z ∈ V) (ht : (support z).card ≤ 6)
    (h₁ : 0 ≤ weight z a) (h₂ : weight z b ≤ 0)
    (h₃ : 0 ≤ weight z c) (h₄ : weight z d ≤ 0) : z = 0 := by
  obtain ⟨r,hr⟩ := s.exhausts ha hb hc hd hp hq hh hV hW hf hz
  have he := s.zero r ((hr _ ha).symm ▸ h₁) ((hr _ hb).symm ▸ h₂)
    ((hr _ hc).symm ▸ h₃) ((hr _ hd).symm ▸ h₄)
  refine small_annihilator hg ?_ ht
  intro x hx
  rw [← hr _ hx,he,map_zero,symmetry,map_zero]

end RankCompetition.NR01.Gale.Flag
