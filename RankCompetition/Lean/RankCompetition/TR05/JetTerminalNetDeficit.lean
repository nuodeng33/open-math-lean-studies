module

public import RankCompetition.TR05.JetTerminalNetMap

/-!
Enlarging a subspace by all broadcasts costs at most the sum of the
codimensions of the already available directions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

open Circuit
variable {I A B : Type} [Fintype I]

def raiseSpace (D : Net I) (z : I → Seed A B) (S : Bands I A B) : Bands I A B :=
  S ⊔ ⨆ i, (send (D.F i) (z i) (D.n i)).range

private theorem sum_ranges_bound {W : Type} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] (S : Submodule ℝ W) (L : ∀ i, V i →ₗ[ℝ] W)
    (U : ∀ i, Submodule ℝ (V i)) (h : ∀ i, ∀ x ∈ U i, L i x ∈ S) :
    finrank ℝ ↥(S ⊔ ⨆ i, (L i).range) + (∑ i, finrank ℝ (U i)) ≤
      finrank ℝ S + ∑ i, finrank ℝ (V i) := by
  let g := LinearMap.lsum ℝ V ℝ L
  let m := S.subtype.coprod g
  have hr : S ⊔ (⨆ i, (L i).range) ≤ m.range := by
    unfold m
    rw [LinearMap.range_coprod,Submodule.range_subtype]
    refine sup_le_sup le_rfl (iSup_le fun i => ?_)
    rintro _ ⟨x,rfl⟩
    exact ⟨Pi.single i x,LinearMap.lsum_piSingle ℝ V ℝ L i x⟩
  let e : (∀ i, U i) →ₗ[ℝ] (∀ i, V i) :=
    ⟨⟨fun x i => (x i).val,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hs (x : ∀ i, U i) : g (e x) ∈ S := by
    simp only [g,LinearMap.lsum_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    exact S.sum_mem (fun i _ => h i _ (x i).property)
  let g₀ := (g.comp e).codRestrict S hs
  let j := (-g₀).prod e
  have hi : Function.Injective j := by
    intro x y he
    exact funext fun i => Subtype.ext (congrFun (congrArg Prod.snd he) i)
  have hk : j.range ≤ m.ker := by
    rintro _ ⟨x,rfl⟩
    change -g (e x) + g (e x) = 0
    exact neg_add_cancel _
  have he := (Nat.add_le_add (Submodule.finrank_mono hr) (Submodule.finrank_mono hk)).trans_eq
    m.finrank_range_add_finrank_ker
  rwa [LinearMap.finrank_range_of_inj hi,finrank_prod,finrank_pi_fintype,finrank_pi_fintype] at he

theorem fee [Fintype A] [Fintype B] (D : Net I) (z : I → Seed A B) (S : Bands I A B)
    (M : ∀ i, D.Room i A B)
    (h : ∀ i, ∀ v ∈ front (M i), send (D.F i) (z i) (D.n i) v ∈ S) :
    finrank ℝ (D.raiseSpace z S) + (∑ i, finrank ℝ (front (M i))) ≤
      finrank ℝ S + ∑ i, finrank ℝ (Board (↥(D.F i)) A (D.n i)) :=
  sum_ranges_bound S (fun i => send (D.F i) (z i) (D.n i)) (fun i => front (M i)) h

end RankCompetition.TR05.Jet.Terminal.Net
