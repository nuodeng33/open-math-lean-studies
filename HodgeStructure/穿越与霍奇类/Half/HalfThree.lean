import HalfEnd

noncomputable section
open Finset StructureCompetition Module LogRank LogRank.RealMenu
namespace HalfTest

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

theorem equalPair {i j : ι} (h : i ≠ j) {q : ℕ} (hq : Fintype.card ι = q+1) :
    ∃ a : FreeIndex ι q, ∀ y : ι → ℝ, y i = y j → y ∈ freeStrategy ι q a := by
  let f : (ι → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j
  obtain ⟨a,ha⟩ := asStrategy f (fun k => if i = k then 1 else 0)
    (by simp [f,h]) hq
  exact ⟨a,fun y hy => ha y (by simp [f,hy])⟩

omit [DecidableEq ι] in
theorem lifts (x z : ι → ℝ) :
    dist (fun i => (x i : ℂ)) (fun i => (z i : ℂ)) ≤ dist x z := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  simpa [dist_eq_norm,← Complex.ofReal_sub] using dist_le_pi_dist x z i

theorem singleLower (g : X → ι → Bool) {q : ℕ} (hq : q < Fintype.card ι)
    (hg : ∀ s : Finset ι, ∃ x, ∀ t, g x t = true ↔ t ∈ s) :
    1/2 ≤ freeMenuError g q 1 := by
  apply le_csInf (W_set_nonempty (freeStrategy ι q) (targets g) (by decide : 1 ≤ 1))
  rintro _ ⟨T,ht,hT,rfl⟩
  obtain ⟨b,hb⟩ := ht
  obtain ⟨u,hu,h⟩ := projected id hq b.val b.property
  obtain ⟨s,hs⟩ := splitSix u hu
  obtain ⟨x,hx⟩ := hg s
  refine le_trans ?_ (menuPointErr_le_menuErr _ (targets_compact g) T _ (row_target g x))
  refine Finset.le_inf' _ _ ?_
  intro a ha
  rw [card_le_one.mp hT a ha b hb,strategyErr_eq_infDist_S,
      Metric.le_infDist (freeStrategy_nonempty _ _ _)]
  intro z hz
  have hn : Normal {fun i => (z i : ℂ)} u := by
    refine ⟨hu,?_⟩
    rintro _ rfl
    simpa using h z hz
  have ed := distance hn s (Set.mem_singleton _)
  have eq : bits s = fun i => ((bitMatrix g).row x i : ℂ) := by
    funext i
    change _ = (bitMatrix g x i : ℂ)
    by_cases hh : i ∈ s <;> simp [bits,hx,hh]
  rw [eq] at ed
  linarith [lifts ((bitMatrix g).row x) z]

theorem threeUpper (g : X → ι → Bool) {i j k l : ι} (e : Apart i j k l)
    {q : ℕ} (hq : Fintype.card ι = q+1) :
    freeMenuError g q 3 ≤ 0 := by
  classical
  obtain ⟨a,ha⟩ := equalPair e.1 hq
  obtain ⟨b,hb⟩ := equalPair e.2.1 hq
  obtain ⟨c,hc⟩ := equalPair e.2.2.2.1 hq
  refine realCover g (insert_nonempty a {b,c}) ?_ ?_
  · have hcard : (insert b {c} : Finset (FreeIndex ι q)).card ≤ 2 :=
      (card_insert_le b _).trans (by simp)
    exact (card_insert_le a _).trans (Nat.succ_le_succ hcard)
  intro s
  have h : bits s i = bits s j ∨ bits s i = bits s k ∨ bits s j = bits s k := by
    have hi := zeroOrOne s i
    have hj := zeroOrOne s j
    have hk := zeroOrOne s k
    grind
  rcases h with h|h|h
  · exact ⟨a,by simp,bits s,ha _ (congrArg Complex.re h),(dist_self _).le⟩
  · exact ⟨b,by simp,bits s,hb _ (congrArg Complex.re h),(dist_self _).le⟩
  · exact ⟨c,by simp,bits s,hc _ (congrArg Complex.re h),(dist_self _).le⟩

end HalfTest
