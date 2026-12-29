module

public import RankCompetition.TR05.JetRoute

/-!
The assigned rank demands sum to the expected dimension in the larger format.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
variable {Q J I R : Type} [Fintype I] [Fintype J] [DecidableEq J]

theorem separate_rows [Fintype Q] (W : J → Submodule ℝ (Q → ℝ))
    (V : Submodule ℝ (J → Q → ℝ))
    (h : ∀ a, W a ≤ V.comap (LinearMap.single ℝ (fun _ : J => Q → ℝ) a)) :
    ∑ a, finrank ℝ (W a) ≤ finrank ℝ V := by
  let L : (∀ a, W a) →ₗ[ℝ] (J → Q → ℝ) :=
    ⟨⟨fun x a => (x a).val,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hi : Function.Injective L := by
    intro u v e
    exact funext fun a => Subtype.ext (congrFun e a)
  have hl : L.range ≤ V := by
    rintro _ ⟨v,rfl⟩
    have he : L v = ∑ a, Pi.single a (v a).val := by
      funext a
      simp [L,Finset.sum_apply,Pi.single_apply]
    rw [he]
    exact V.sum_mem fun a _ => h a (v a).property
  have hh := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi_fintype] at hh
  exact hh

theorem weights (c : I → J) (b : I → ℕ) :
    ∑ a, ∑ i ∈ fiber c a, b i = ∑ i, b i := by
  unfold fiber
  simp only [sum_filter]
  rw [sum_comm]
  simp

theorem total_demand (c : I → J) (b : I → ℕ) (h : ℕ) :
    (∑ a, demand h b (fiber c a)) + ∑ i, b i =
      (∑ i, b i) * (h + Fintype.card J) + Fintype.card I := by
  have hc : ∑ a, (fiber c a).card = Fintype.card I := by
    simpa using weights c (fun _ => 1)
  have hd : (∑ a, ∑ i ∈ (fiber c a)ᶜ, b i) + ∑ i, b i =
      Fintype.card J * ∑ i, b i := by
    conv_lhs => rhs;rw [← weights c b]
    rw [add_comm,← sum_add_distrib]
    simp only [sum_add_sum_compl,sum_const,card_univ,smul_eq_mul]
  unfold demand
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,weights,hc,add_assoc,hd,
    mul_add,mul_comm (Fintype.card J)]
  omega

end RankCompetition.TR05.Jet
