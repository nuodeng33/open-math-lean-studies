import LiftSharp

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι P : Type*}
variable {D : Family ι P E} [Nonempty ι]
variable [FiniteDimensional ℝ E] [Nontrivial E]


theorem angle_nonneg (hd : Round D) {j : ℕ} (hj : 1 ≤ j) : 0 ≤ angle D j := by
  obtain ⟨hc,hn⟩ := compactUnit (E:=E)
  exact (W_inf_nonneg _ hc hn).trans (W_inf_le_W _ hc hn hd.1 hj)

/-- No finiteness of the strategy space is needed if the menu may depend on the slack. -/
theorem optimize (hd : Round D) {j : ℕ} (hj : 1 ≤ j)
    {r δ : ℝ} (h : r + δ < 1 - (angle D j)^2/2) :
    ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ j ∧
      ∀ A k, Batch D A k →
        ∃ B, Extension D A B T ∧ Robust D A B k δ r := by
  obtain ⟨hs,hn⟩ := compactUnit (E:=E)
  have hp : 0 < 2-2*(r+δ) := by nlinarith [sq_nonneg (angle D j)]
  have ha : angle D j < Real.sqrt (2-2*(r+δ)) := by
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (2-2*(r+δ))]
  obtain ⟨t,⟨T,hT,hc,rfl⟩,ht⟩ := exists_lt_of_csInf_lt
    (W_set_nonempty D.ideal (sphere (0:E) 1) hj) ha
  have ht' := pow_lt_pow_left₀ ht (menuErr_nonneg D.ideal hs hn T hT)
    (show 2 ≠ 0 by decide)
  rw [Real.sq_sqrt hp.le] at ht'
  obtain ⟨u,hu,hu'⟩ := exists_between
    (show r+δ < 1 - menuErr D.ideal (sphere (0:E) 1) T hT ^2/2 by linarith)
  refine ⟨T,hT,hc,?_⟩
  intro A k hB
  apply realize hB hu
  intro x hx
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hT (fun i => strategyErr D.ideal i x)
  have he' : menuPointErr D.ideal T hT x = strategyErr D.ideal i x := he
  obtain ⟨y,hy,hc⟩ := cap hd hx (he' ▸ menuPointErr_le_menuErr D.ideal hs T hT hx :
    strategyErr D.ideal i x ≤ menuErr D.ideal (sphere (0:E) 1) T hT) hu'
  exact ⟨y,Set.mem_iUnion₂.mpr ⟨i,hi,hy⟩,hc⟩

theorem obstructAll (hd : Round D) {j : ℕ} (hj : 1 ≤ j)
    {A B : Finset P} {k : ℕ} {δ r : ℝ} {T : Finset ι} (ht : T.Nonempty)
    (hc : T.card ≤ j) (hb : Extension D A B T)
    (h : Robust D A B k δ r) (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    r + δ ≤ 1 - (angle D j)^2/2 := by
  obtain ⟨hs,hn⟩ := compactUnit (E:=E)
  have hit (x : E) (hx : x ∈ sphere (0:E) 1) :
      ∃ i ∈ T, ∃ y ∈ D.ideal i, dist x y ^ 2 ≤ 2 - 2*(r+δ) := by
    obtain ⟨p,hp,hg,hi⟩ := adversary h hr hδ hx
    refine ⟨D.label p,hb.2.2 _ hp hg,D.obs p,hd.2.2 p,?_⟩
    rw [chord x _ hx (hd.2.1 _ (hd.2.2 p))]
    linarith
  have non : 0 ≤ 2 - 2*(r+δ) := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi,y,hy,hp⟩ := hit x hx
    exact (sq_nonneg _).trans hp
  have cmp : angle D j ≤ Real.sqrt (2 - 2*(r+δ)) := by
    apply (W_le_menuErr D.ideal hs hn T ht hc).trans
    apply (menuErr_le_iff D.ideal hn T ht _ hs).mpr
    intro x hx
    obtain ⟨i,hi,y,hy,hp⟩ := hit x hx
    apply (Finset.inf'_le (f := fun j => strategyErr D.ideal j x) hi).trans
    change strategyErr D.ideal i x ≤ _
    unfold strategyErr closedAttainable
    rw [infDist_closure]
    exact (infDist_le_dist_of_mem hy).trans (Real.le_sqrt_of_sq_le hp)
  have nn := angle_nonneg hd hj
  have hc' := pow_le_pow_left₀ nn cmp 2
  rw [Real.sq_sqrt non] at hc'
  linarith

end
end SharedLift
