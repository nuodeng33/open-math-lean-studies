module

public import RankCompetition.NR01.TransferCodes
public import RankCompetition.NR01.OddShelling

/-! Every vertex family of a finite-dimensional orthant slice is
reversible. Extending the objective from the active coordinates allows
nonsimple vertices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

lemma distinct_objective (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) :
    ∃ f : (I → ℝ) →ₗ[ℝ] ℝ, Function.Injective (fun x : Points W b => f x.val) := by
  let P := {p : Points W b × Points W b // p.1 ≠ p.2}
  let K := fun p : P => (weight (p.val.1.val - p.val.2.val)).ker
  have hk (p : P) : K p ≠ ⊤ := by
    intro he
    apply p.property
    apply Subtype.ext
    ext i
    have h := Submodule.eq_top_iff'.mp he (Pi.single i 1)
    change weight (p.val.1.val - p.val.2.val) (Pi.single i 1) = 0 at h
    simpa [weight_apply,Pi.single_apply,sub_eq_zero] using h
  have hu : Dense (⋂ p : P, (↑(K p) : Set (I → ℝ))ᶜ) :=
    dense_iInter_of_isOpen (fun p => (K p).isClosed_of_finiteDimensional.isOpen_compl)
      (fun p => dense_outside (hk p))
  obtain ⟨u,hu⟩ := hu.nonempty
  refine ⟨weight u,?_⟩
  intro x y he
  by_contra hne
  have ht := Set.mem_iInter.mp hu (⟨(x,y),hne⟩ : P)
  change weight (x.val-y.val) u ≠ 0 at ht
  apply ht
  have hz : weight u (x.val-y.val) = 0 := by rw [map_sub,sub_eq_zero];exact he
  simpa [weight_apply,mul_comm] using hz

lemma represented (f : (I → ℝ) →ₗ[ℝ] ℝ) (x : Points W b) :
    ∃ a : active x.val → ℝ, ∀ y : Points W b,
      f y.val - f x.val = ∑ i : active x.val, a i * y.val i.val := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (restr W (active x.val))
    (LinearMap.ker_eq_bot.mpr x.property.2.inj)
  let F := f.comp (W.subtype.comp g)
  refine ⟨fun i => F (Pi.single i 1),fun y => ?_⟩
  let d : W := ⟨y.val - x.val, diff_mem y.property.1.1 x.property.1.1⟩
  have hsum : restr W (active x.val) d =
      ∑ i : active x.val, y.val i.val • Pi.single i (1:ℝ) := by
    ext i
    change y.val i.val - x.val i.val = _
    rw [mem_active.mp i.property]
    simp [Finset.sum_apply,Pi.single_apply]
  have he : F (restr W (active x.val) d) = f y.val - f x.val := by
    unfold F
    rw [LinearMap.comp_apply,LinearMap.comp_apply,show g (restr W (active x.val) d) = d from LinearMap.congr_fun hg d]
    exact map_sub _ _ _
  rw [← he,hsum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem vertices_reversible [DecidableEq I] (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) :
    Reversible (fun x : Points W b => active x.val) := by
  obtain ⟨f,hf⟩ := distinct_objective W b
  choose a ha using represented (W := W) (b := b) f
  let P := fun x : Points W b =>
    ((univ : Finset (active x.val)).filter fun i => 0 < a x i).image Subtype.val
  have hp (x : Points W b) : P x ⊆ active x.val := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have hm (x : Points W b) (i : active x.val) : i.val ∈ P x ↔ 0 < a x i := by
    constructor
    · intro hi
      obtain ⟨j,hj,e⟩ := mem_image.mp hi
      rw [← (Subtype.ext e : j = i)]
      exact (mem_filter.mp hj).2
    exact fun he => mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have hl (x y : Points W b) (h : P x ⊆ active y.val) : f y.val ≤ f x.val := by
    rw [← sub_nonpos,ha]
    refine sum_nonpos fun i _ => ?_
    rcases le_or_gt (a x i) 0 with h₁|h₁
    · exact mul_nonpos_of_nonpos_of_nonneg h₁ (y.property.1.2 _)
    rw [mem_active.mp (h ((hm x i).mpr h₁)),mul_zero]
  have hr (x y : Points W b) (h : active x.val \ P x ⊆ active y.val) :
      f x.val ≤ f y.val := by
    rw [← sub_nonneg,ha]
    refine sum_nonneg fun i _ => ?_
    rcases le_or_gt (a x i) 0 with h₁|h₁
    · have hn : i.val ∉ P x := fun e => h₁.not_gt ((hm x i).mp e)
      rw [mem_active.mp (h (mem_sdiff.mpr ⟨i.property,hn⟩)),mul_zero]
    exact mul_nonneg h₁.le (y.property.1.2 _)
  exact ⟨P,hp,fun x y u v => hf (le_antisymm (hl y x v) (hl x y u)),
    fun x y u v => hf (le_antisymm (hr x y u) (hr y x v))⟩

end RankCompetition.NR01.Transfer
