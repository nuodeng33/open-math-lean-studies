module

public import StructureCompetition.Symmetric.SpectralPadding

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}




/-- At a tuple A require all sufficiently close feasible outputs to lift
near A, staying in the set of exact-support decompositions. -/
def supportLift (A : Fin m → RankOneAtom 𝕜 n) : Prop :=
  ∀ U ∈ 𝓝 A, ∀ᶠ Z in 𝓝 (effMap 𝕜 n m A), Z.1.rank ≤ m →
    Z ∈ effMap 𝕜 n m '' (U ∩ exactSupport 𝕜 n m)

lemma supportLift_permute (e : Equiv.Perm (Fin m)) {A : Fin m → RankOneAtom 𝕜 n}
    (h : supportLift (A ∘ e)) : supportLift A := by
  intro U hu
  have hc : Continuous (fun C : Fin m → RankOneAtom 𝕜 n => C ∘ e.symm) :=
    continuous_pi fun j => continuous_apply (e.symm j)
  have he : (A ∘ e) ∘ e.symm = A := funext fun i => by simp
  have h' := h _ (hc.continuousAt.preimage_mem_nhds (x := A ∘ e) (t := U) (by rwa [he]))
  rw [effMap_permute] at h'
  filter_upwards [h'] with Z hz hr
  obtain ⟨C,⟨hC,hS⟩,hZ⟩ := hz hr
  exact ⟨C ∘ e.symm, ⟨hC,(exactSupport_permute _ _).mpr hS⟩,
    (effMap_permute _ _).trans hZ⟩

lemma prepend_pivot_exact {Z : HermMat 𝕜 n} {u : Fin n → 𝕜} (h : pivotValue u Z ≠ 0)
    {C : Fin m → RankOneAtom 𝕜 n} (hs : C ∈ exactSupport 𝕜 n m)
    (he : effMap 𝕜 n m C = Z - (pivot u Z).1) :
    prepend (pivot u Z) C ∈ exactSupport 𝕜 n (m+1) ∧
      effMap 𝕜 n (m+1) (prepend (pivot u Z) C) = Z := by
  have hout : effMap 𝕜 n (m+1) (prepend (pivot u Z) C) = Z := by
    rw [prepend_sum, he, add_sub_cancel]
  refine ⟨le_antisymm (rank_le_support _) ?_,hout⟩
  have hd := pivot_rank_drop h
  change (effMap 𝕜 n m C).1.rank = supportCount C at hs
  rw [he] at hs
  rw [hout, supportCount_succ]
  change (if pivot u Z ≠ 0 then 1 else 0) + supportCount C ≤ Z.1.rank
  split <;> omega

/-- Lift the active head by Schur elimination, then lift the residual.
The strict drop and the slot upper bound force equality of ranks. -/
lemma supportLift_head {A : Fin (m+1) → RankOneAtom 𝕜 n}
    (hs : A ∈ exactSupport 𝕜 n (m+1)) (ha : A 0 ≠ 0)
    (ih : supportLift (Fin.tail A)) : supportLift A := by
  let T := effMap 𝕜 n m (Fin.tail A)
  let Y := effMap 𝕜 n (m+1) A
  have hsum : Y = (A 0).1 + T := effMap_succ A
  obtain ⟨hT,hlt⟩ := tail_exactSupport hs ha
  obtain ⟨u,hu,hA⟩ := separating_pivot (A 0) T (by rwa [← hsum])
  rw [← hsum] at hu hA
  let R := fun Z : HermMat 𝕜 n => Z - (pivot u Z).1
  have hR : R Y = T := by dsimp only [R]; rw [hA, hsum, add_sub_cancel_left]
  have hc : Tendsto R (𝓝 Y) (𝓝 T) := by
    rw [← hR]
    exact tendsto_id.sub (continuous_subtypeVal.continuousAt.tendsto.comp (pivot_continuousAt hu))
  intro U hU
  have hp : (fun p : RankOneAtom 𝕜 n × (Fin m → RankOneAtom 𝕜 n) => prepend p.1 p.2) ⁻¹' U
      ∈ 𝓝 (A 0, Fin.tail A) :=
    continuous_prepend.continuousAt.preimage_mem_nhds (by simpa [prepend] using hU)
  obtain ⟨V,hv,W,hw,hvw⟩ := mem_nhds_prod_iff.mp hp
  have hn : ∀ᶠ Z in 𝓝 Y, pivotValue u Z ≠ 0 :=
    (continuous_pivotValue _).continuousAt.eventually_ne hu
  have hhead : ∀ᶠ Z in 𝓝 Y, pivot u Z ∈ V :=
    (pivot_continuousAt hu).preimage_mem_nhds (by rwa [hA])
  filter_upwards [hn,hhead,hc.eventually (ih W hw)] with Z hz hZ he hr
  obtain ⟨C,⟨hC,hcs⟩,heq⟩ := he (Nat.le_of_lt_succ ((pivot_rank_drop hz).trans_le hr))
  obtain ⟨hs',hout⟩ := prepend_pivot_exact hz hcs heq
  exact ⟨_,⟨hvw (show (pivot u Z,C) ∈ V ×ˢ W from ⟨hZ,hC⟩),hs'⟩,hout⟩

theorem supportLift_of_exact {A : Fin m → RankOneAtom 𝕜 n} (hs : A ∈ exactSupport 𝕜 n m) :
    supportLift A := by
  induction m with
  | zero =>
    have ha : A = fun _ => 0 := funext fun i => Fin.elim0 i
    subst A
    intro U hu
    simpa [effMap] using zero_exact_lifting U hu
  | succ m ih =>
    by_cases h : ∀ i, A i = 0
    · have ha : A = fun _ => 0 := funext h
      subst A
      intro U hu
      simpa [effMap] using zero_exact_lifting U hu
    push Not at h
    obtain ⟨i,hi⟩ := h
    let e := Equiv.swap (0 : Fin (m+1)) i
    have ht := (exactSupport_permute e A).mpr hs
    have hn : (A ∘ e) 0 ≠ 0 := by simpa [e]
    exact supportLift_permute e (supportLift_head ht hn (ih (tail_exactSupport ht hn).1))

/-- The restriction to exact-support decompositions is open into the
original target, with no assumption of ambient openness of the domain. -/
theorem exactSupport_open :
    IsOpenMap (restrictToTarget (effMap 𝕜 n m) (exactSupport 𝕜 n m)) := by
  rw [isOpenMap_restrictToTarget_iff_subset_glaeserStep]
  intro A hs
  rw [mem_glaeserStep_iff]
  refine ⟨hs,fun U hU => ?_⟩
  rw [closure_range_effMap]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (supportLift_of_exact hs U hU),
    self_mem_nhdsWithin] with Z hZ hr using hZ hr

theorem stableCore_eq_exactSupport (hm : m ≤ n) :
    stableCore (effMap 𝕜 n m) = exactSupport 𝕜 n m :=
  Set.Subset.antisymm ((stableCore_subset_openLocus _).trans (openLocus_subset_exactSupport hm))
    (subset_stableCore_of_isOpenMap _ exactSupport_open)

theorem openLocus_eq_stableCore (hm : m ≤ n) :
    openLocus (effMap 𝕜 n m) = stableCore (effMap 𝕜 n m) :=
  Set.Subset.antisymm ((openLocus_subset_exactSupport hm).trans
    (stableCore_eq_exactSupport hm).symm.subset) (stableCore_subset_openLocus _)

/-- SYMMETRIC §1, largest open restriction including all zero patterns. -/
theorem stableCore_iff_active_independent (hm : m ≤ n) (A : Fin m → RankOneAtom 𝕜 n) :
    A ∈ stableCore (effMap 𝕜 n m) ↔
      LinearIndepOn 𝕜 (fun i => atomDir (A i)) {i | A i ≠ 0} := by
  rw [stableCore_eq_exactSupport hm, support_rank_iff_independent]

theorem glaeser_stabilizes_one (hm : m ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    glaeserIter (effMap 𝕜 n m) j = exactSupport 𝕜 n m := by
  have he : glaeserIter (effMap 𝕜 n m) 1 = stableCore (effMap 𝕜 n m) :=
    (glaeserIter_one _).trans (openLocus_eq_stableCore hm)
  rw [← stableCore_eq_exactSupport hm]
  exact Set.Subset.antisymm ((glaeserIter_antitone _ hj).trans he.subset)
    (stableCore_subset_glaeserIter _ _)

/-- Padding with zeros gives exact attainment everywhere on the target. -/
theorem stableCore_image (hm : m ≤ n) :
    effMap 𝕜 n m '' stableCore (effMap 𝕜 n m) = rankLocus 𝕜 n m := by
  rw [stableCore_eq_exactSupport hm]
  apply Set.Subset.antisymm
  · rintro _ ⟨A,_,rfl⟩
    exact effMap_rank_le A
  · intro Y hy
    obtain ⟨A,hA,he,-⟩ := small_exact_decomposition Y (show Y.1.rank ≤ m from hy)
    exact ⟨A,hA,he⟩

end StructureCompetition.RankOneAtom
