module

public import RankCompetition.TR05.JetTerminalFlexFixed
public import RankCompetition.TR05.JetTerminalFlexPerturb

/-!
Append passive radial lists while keeping prescribed left coordinates.
The old space can absorb every discarded coordinate of a restricted list.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

open Circuit RankCompetition.TR05.Group

private theorem outside {A B : Type} [Fintype A] [Fintype B] {W : Space A B}
    {P : Finset A} (hm : ∀ x ∉ P, ∀ b, unitCell x b ∈ W)
    (v : Grid A B) (hv : ∀ x ∈ P, ∀ b, v (x,b) = 0) : v ∈ W := by
  have he : v = ∑ p : A × B, v p • unitCell p.1 p.2 := by
    funext p
    simp [unitCell,Finset.sum_apply,Pi.single_apply]
  rw [he]
  apply W.sum_mem
  rintro ⟨x,b⟩ _
  by_cases hx : x ∈ P
  · rw [hv x hx b,zero_smul]
    exact W.zero_mem
  · exact W.smul_mem _ (hm x hx b)

private theorem add_passive {A B : Type} [Fintype A] [Fintype B]
    (W : Space A B) (n : ℕ) (P : Finset A) (hp : P.card ≤ n)
    (hm : P = ∅ ∨ ∀ x ∉ P, ∀ b, unitCell x b ∈ W)
    {d : ℕ} (hd : d ≤ finrank ℝ W) (hw : d+n ≤ Fintype.card A * Fintype.card B) :
    ∃ z : Seed A B, Contains z n P ∧
      ∀ V : Space A B, W ≤ V → (∀ p < n, line z p ∈ V) → d+n ≤ finrank ℝ V := by
  obtain ⟨U,hu,he⟩ := smaller W hd
  have hr : finrank ℝ U + n ≤ Fintype.card A * Fintype.card B := by rwa [he]
  have hx : ∃ y z : Seed A B, Apart U.subtype (range n) (line y) ∧ Contains z n P ∧
      ∀ p < n, line y p - line z p ∈ W := by
    rcases hm with rfl | hm
    · obtain ⟨y,hy⟩ := free_grid U n hr
      exact ⟨y,y,hy,by simp [Contains],by simp⟩
    obtain ⟨y,z,hy,hz,hc⟩ := choose_passive U n P hp hr
    refine ⟨y,z,hy,hc,fun p h => outside hm _ ?_⟩
    intro x ha b
    rw [Pi.sub_apply,hz p h x ha b,sub_self]
  obtain ⟨y,z,hy,hz,hmem⟩ := hx
  refine ⟨z,hz,?_⟩
  intro V hv h
  have hline (p : ℕ) (h₀ : p < n) : line y p ∈ V := by
    simpa only [sub_add_cancel] using V.add_mem (hv (hmem p h₀)) (h p h₀)
  let T := adjoin U.subtype (range n) (line y)
  have hv' : T.range ≤ V := by
    rintro _ ⟨⟨v,c⟩,rfl⟩
    change v.val + ∑ j : ↥(range n), c j • line y j.val ∈ V
    exact V.add_mem (hv (hu v.property))
      (V.sum_mem fun j _ => V.smul_mem _ (hline _ (mem_range.mp j.property)))
  have hdim := Submodule.finrank_mono hv'
  rwa [LinearMap.finrank_range_of_inj (show Function.Injective T from hy),
    finrank_prod,finrank_pi,Fintype.card_coe,card_range,he] at hdim

theorem many_passive {I A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (W : Space A B) (n : I → ℕ) (S : Finset I) (P : I → Finset A)
    (hp : ∀ i ∈ S, (P i).card ≤ n i)
    (hm : ∀ i ∈ S, P i = ∅ ∨ ∀ x ∉ P i, ∀ b, unitCell x b ∈ W)
    {d : ℕ} (hd : d ≤ finrank ℝ W)
    (hw : d + ∑ i ∈ S, n i ≤ Fintype.card A * Fintype.card B) :
    ∃ z : I → Seed A B, (∀ i ∈ S, Contains (z i) (n i) (P i)) ∧
      ∀ V : Space A B, W ≤ V → (∀ i ∈ S, ∀ p < n i, line (z i) p ∈ V) →
        d + ∑ i ∈ S, n i ≤ finrank ℝ V := by
  induction S using Finset.induction_on generalizing W d with
  | empty =>
    refine ⟨0,by simp,fun V h _ => ?_⟩
    simpa using hd.trans (Submodule.finrank_mono h)
  | @insert i S hi ih =>
    rw [sum_insert hi,← add_assoc] at hw ⊢
    obtain ⟨z,hz,hgrow⟩ := add_passive W (n i) (P i) (hp i (mem_insert_self ..))
      (hm i (mem_insert_self ..)) hd (by omega)
    let U := W ⊔ Submodule.span ℝ (line z '' Set.Iio (n i))
    have hU : W ≤ U := le_sup_left
    have hr : d+n i ≤ finrank ℝ U := hgrow U hU fun p h =>
      (show Submodule.span ℝ (line z '' Set.Iio (n i)) ≤ U from le_sup_right)
        (Submodule.subset_span ⟨p,h,rfl⟩)
    obtain ⟨w,hw',hnext⟩ := ih U (fun j h => hp j (mem_insert_of_mem h))
      (fun j h => (hm j (mem_insert_of_mem h)).imp_right (fun h' x hx b => hU (h' x hx b))) hr hw
    have he (j : I) (hj : j ∈ S) : Function.update w i z j = w j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    refine ⟨Function.update w i z,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · simpa using hz
      · rw [he j h]
        exact hw' j h
    intro V hv hs
    apply hnext V
    · refine sup_le hv (Submodule.span_le.mpr ?_)
      rintro _ ⟨p,hp',rfl⟩
      simpa using hs i (mem_insert_self ..) p hp'
    · intro j hj
      rw [← he j hj]
      exact hs j (mem_insert_of_mem hj)

end RankCompetition.TR05.Jet.Terminal.Net
