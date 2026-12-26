module

public import RankCompetition.TR05.ArcTest
public import RankCompetition.TR05.CubicEscape

/-!
If all moving tangents stay in the original column span, robust
independence of the separated pairs leads to a contradiction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable (C : Chart K Q)
variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
variable [Fintype K] [Fintype Q] {S : Finset P} {i : P} {z : Nodes P Y K}

omit [Fintype K] [Fintype Q] in
theorem tagged_kernel (hi : i ∈ S) (z : Nodes P Y K) :
    ¬ Function.Injective (columns C S z) := by
  let w : Weights P Y K := (Pi.single i (0,(1,0)),0)
  have h0 : columns C S z w = 0 := by
    rw [columns_apply,sum_eq_single i]
    · simp [w,block,hi,doublet_apply]
    · intro j _ h; simp [w,h]
    · simp
  intro h
  have he := h (h0.trans (map_zero _).symm)
  have hu := congrArg (fun v : Weights P Y K => (v.1 i).2.1) he
  simp [w] at hu

omit [Fintype K] [Fintype Q] in
theorem expanded_le (S : Finset P) (z : Nodes P Y K) (g : P → Pt K)
    (hg : ∀ i ∈ S, ∀ u, tangent C (g i) u ∈ (columns C S z).range) :
    (columns C ∅ ((fun i => ((z.1 i).1, if i ∈ S then g i - (z.1 i).1 else
      (z.1 i).2)),z.2)).range ≤ (columns C S z).range := by
  rintro _ ⟨w,rfl⟩
  rw [columns_apply]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i _
    simp only [block,notMem_empty,ite_false,splitpair_apply]
    apply Submodule.add_mem _ (insert_left C S i z _)
    by_cases e : i ∈ S
    · rw [ite_eq_left e,add_sub_cancel]
      exact hg i e _
    rw [ite_eq_right e]
    exact insert_right C e z _
  exact Submodule.sum_mem _ fun j _ => insert_ordinary C j z _

omit [Fintype Q] in
theorem impossible (hs : S.Nonempty) (hr : Robust C S z)
    (hc : ∀ i ∈ S, ∃ γ, Stays C S z i γ) : False := by
  have h : ∀ i, ∃ γ, i ∈ S → Stays C S z i γ := by
    intro i
    by_cases e : i ∈ S
    · obtain ⟨γ,hγ⟩ := hc i e
      exact ⟨γ,fun _ => hγ⟩
    exact ⟨0,fun h' => (e h').elim⟩
  choose g hg using h
  have ha := hr (slopes S z g) (approaches fun j hj => ⟨(hg j hj).1,(hg j hj).2.1⟩)
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ S, ∀ u, tangent C (g i t) u ∈ (columns C S z).range := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j ∈ S
    · exact (hg j hj).2.2.mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (hj h').elim
  obtain ⟨t,ht,ht',hne⟩ := (ha.and ((hb.filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  rw [actual S z g hne] at ht
  have hm := Submodule.finrank_mono (expanded_le C S z (fun j => g j t) ht')
  rw [LinearMap.finrank_range_of_inj ht] at hm
  have hdim := (columns C S z).finrank_range_add_finrank_ker
  have hk : (columns C S z).ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨i,hi⟩ := hs
  exact tagged_kernel C hi z (LinearMap.ker_eq_bot.mp hk)

/-- At least one cubic really contributes a new direction. -/
theorem escape {a : Nodes P Y K} (hs : S.Nonempty)
    (ha : Function.Injective (columns C ∅ a)) (hz : Good C S z) :
    ∃ b : Nodes P Y K, Good C S b ∧ ∃ i ∈ S, cubic C (b.1 i) ∉ (columns C S b).range := by
  by_contra! hf
  obtain ⟨f,hp,⟨x,hx⟩,ho⟩ := ((good_open C hz).and
    ((Growth.maximal _ (columns_poly C S)).and (robust_open C ha S)))
  obtain ⟨_,hm,hr⟩ := ho x hx
  apply impossible C hs hr
  intro j hj
  apply local_curve C hj hm
  filter_upwards [((poly_smooth hp).continuous.tendsto x).eventually
    (isOpen_ne.mem_nhds hx)] with b hb
  exact hf b (ho b hb).1 j hj

end RankCompetition.TR05.Confluence
