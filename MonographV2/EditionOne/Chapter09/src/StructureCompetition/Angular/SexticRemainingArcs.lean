module
public import StructureCompetition.Angular.SexticProductCover

/-! The non-long component outputs in the sextic are literally arcs of length
strictly below π, not merely dominated by a larger arc. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Filter Set Topology
noncomputable section
variable {η : ℝ} {φ : ℝ → ℝ}

private theorem SixLift.quadrant_lengths (h : SixLift η φ) {u v c : ℝ}
    (hc : c≤u) (hu : u<c+π/2) (m : MaximalPiece φ u v)
    (flip : Bool) (shift : ∀x, φ (x+c)=if flip then 2*π-φ x else φ x) :
    (min (φ u) (φ v)=0 ∧ max (φ u) (φ v)=2*π-φ bend) ∨
    (min (φ u) (φ v)=φ bend ∧ max (φ u) (φ v)=2*π) ∨ |φ v-φ u|<π := by
  have mid : IsLocalExtr φ (π/2+c) := by
    cases flip
    · right
      apply Filter.Eventually.of_forall
      intro x
      rw [shift]
      simpa only [Bool.false_eq_true,ite_false,h.vertical] using (h.sweep x).2
    · left
      apply Filter.Eventually.of_forall
      intro x
      simp only [shift,ite_true,h.vertical,sub_self]
      exact (h.sweep x).1
  have turn : IsLocalExtr φ (bend+c) := by
    have ht : Tendsto (fun x : ℝ => x-c) (𝓝 (bend+c)) (𝓝 bend) := by
      have hf : Continuous (fun x : ℝ => x-c) := continuous_id.sub continuous_const
      simpa using hf.tendsto (bend+c)
    have ev := ht.eventually h.local_min
    cases flip
    · left
      filter_upwards [ev] with x hx
      have e := shift (x-c)
      rw [sub_add_cancel] at e
      simpa only [shift,ite_false,Bool.false_eq_true,e] using hx
    · right
      filter_upwards [ev] with x hx
      have e := shift (x-c)
      rw [sub_add_cancel] at e
      simp only [shift,ite_true,e]
      exact sub_le_sub_left hx _
  have cut {a : ℝ} (ha : u < a) (he : IsLocalExtr φ a) : v≤a :=
    le_of_not_gt fun hq => m.1.sweeps.2 _ ⟨ha,hq⟩ he
  have hv : v≤π/2+c := cut (by linarith only [hu]) mid
  by_cases small : u<bend+c
  · right;right
    have hv' := cut small turn
    have angles (x : ℝ) (hx : x∈Icc (0:ℝ) bend) : φ x∈Ico (0:ℝ) π := by
      refine ⟨(h.sweep _).1,?_⟩
      by_cases hz : x=0
      · rw [hz,h.start];exact pi_pos
      · exact (h.first (show x∈Ioo 0 (π/4) from
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hz),hx.2.trans_lt bend_lt⟩)).2
    have U := angles (u-c) ⟨by linarith only [hc],by linarith only [small]⟩
    have V := angles (v-c) ⟨by linarith only [hc,m.1.1],by linarith only [hv']⟩
    have eu := shift (u-c);have ev := shift (v-c)
    rw [sub_add_cancel] at eu ev
    rw [eu,ev,abs_lt]
    cases flip <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith only [U.1,U.2,V.1,V.2]
  · have asc : MonotonePiece φ (bend+c) (π/2+c) := by
      refine ⟨by linarith only [bend_half],?_⟩
      have eh (x : ℝ) : φ x = (if flip then 2*π-φ (x-c) else φ (x-c)) := by
        simpa only [sub_add_cancel] using shift (x-c)
      have hmono {x y : ℝ} (hx : x∈Icc (bend+c) (π/2+c)) (hy : y∈Icc (bend+c) (π/2+c)) (hlt : x<y) :
          φ (x-c)<φ (y-c) := h.final_ascent
            ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
            ⟨by linarith only [hy.1],by linarith only [hy.2]⟩ (sub_lt_sub_right hlt _)
      cases flip
      · left;intro x hx y hy hlt;simpa only [eh x,eh y,ite_false,Bool.false_eq_true] using hmono hx hy hlt
      · right;intro x hx y hy hlt;rw [eh x,eh y];exact sub_lt_sub_left (hmono hx hy hlt) _
    obtain ⟨eu,ev⟩ := m.2 _ _ (le_of_not_gt small) hv asc
    rw [←eu,←ev,shift,shift,h.vertical]
    cases flip
    · right;left
      simp only [Bool.false_eq_true,ite_false,min_eq_left (h.sweep _).2,max_eq_right (h.sweep _).2,and_self]
    · left
      simp only [ite_true,sub_self,min_eq_right (sub_nonneg.mpr (h.sweep _).2),
        max_eq_left (sub_nonneg.mpr (h.sweep _).2),and_self]

/-- ANGULAR §3: for every *actual* stable component the closed output
is either of the two displayed long arcs or a closed arc of length < π. -/
theorem SixLift.complete_output_arc_lengths (h : SixLift η φ)
    (C : ConnectedComponents (stableCore (sextic η))) :
    outSet (sextic η) C = arcCone 0 (2*π-φ bend) ∨
    outSet (sextic η) C = arcCone (φ bend) (2*π) ∨
    ∃ a b : ℝ, a≤b ∧ b-a<π ∧ outSet (sextic η) C=arcCone a b := by
  obtain ⟨e,he⟩ := h.data.sector_equiv h.threshold.2 (h.start.trans h.ends.1.symm)
  obtain ⟨q,rfl⟩ := e.surjective C
  let u := q.val.1
  let v := q.val.2
  have m : MaximalPiece φ u v := h.data.piece_maximal q
  have hu : 0≤u := q.property.1.1.1
  have hv : v≤2*π := by simpa [v] using q.property.2.1.1.2
  have hh : (min (φ u) (φ v)=0 ∧ max (φ u) (φ v)=2*π-φ bend) ∨
      (min (φ u) (φ v)=φ bend ∧ max (φ u) (φ v)=2*π) ∨ |φ v-φ u|<π := by
    by_cases h₁ : u<π/2
    · exact h.quadrant_lengths (c:=0) hu (by simpa using h₁) m false (by simp)
    by_cases h₂ : u<π
    · exact h.quadrant_lengths (c:=π/2) (le_of_not_gt h₁) (by linarith only [h₂]) m true h.reflect
    by_cases h₃ : u<π+π/2
    · exact h.quadrant_lengths (c:=π) (le_of_not_gt h₂) h₃ m false h.periodic
    · apply h.quadrant_lengths (c:=π+π/2) (le_of_not_gt h₃) (by linarith only [m.1.1,hv]) m true
      intro x;rw [←add_assoc,h.reflect,h.periodic];rfl
  change closure (sextic η '' stableComponentSet (sextic η) (e q)) = _ ∨ _
  have eq : outSet (sextic η) (e q) = arcCone (min (φ u) (φ v)) (max (φ u) (φ v)) := by
    rw [outSet,←he q]
    exact h.data.monotone_arc m.1
  rcases hh with ⟨lo,hi⟩|⟨lo,hi⟩|hlen
  · left;simpa only [lo,hi] using eq
  · right;left;simpa only [lo,hi] using eq
  · right;right
    exact ⟨_,_,(min_le_left _ _).trans (le_max_left _ _),
      by rw [max_sub_min_eq_abs];exact hlen,eq⟩

/-- The two actual sextic strategies still give zero error when the same
arbitrary real norm is used for the target and for the error. -/
theorem sextic_arbitrary_norm_two {η : ℝ} (hp : 0 < η) (N : RealNorm ℂ)
    {K : Set (WithNorm N)} (hk : IsCompact K) (hn : K.Nonempty) :
    W_M (WithNorm.ofX N ∘ sextic η) K 2 = 0 := by
  classical
  obtain ⟨φ,h⟩ := six_exists hp
  obtain ⟨C,D,hcov⟩ := h.two_actual_outputs_cover
  let g := sextic η
  let e := (normChart N).toHomeomorph
  let F := e ∘ g
  let S := fun c => F '' stableComponentSet F c
  obtain ⟨i,hi⟩ := (stable_components g).closed_output h.onto e
  have cov : closure (S (i C)) ∪ closure (S (i D)) = univ := by
    rw [(hi C).2,(hi D).2,←image_union,hcov,image_univ,e.surjective.range_eq]
  let : Nonempty (ConnectedComponents (stableCore F)) := ⟨i C⟩
  let T : Finset _ := {i C,i D}
  have ht : T.Nonempty := Finset.insert_nonempty _ _
  have hc : T.card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  change W S K 2=0
  apply le_antisymm
  · apply (W_le_menuErr S hk hn T ht hc).trans
    apply (menuErr_le_iff S hn T ht 0 hk).2
    intro x _
    have xu : x∈closure (S (i C)) ∪ closure (S (i D)) := cov.symm ▸ mem_univ x
    rcases xu with hx|hx
    · exact (Finset.inf'_le (f:=fun c => strategyErr S c x) (show i C∈T by simp [T])).trans
        (Metric.infDist_zero_of_mem hx).le
    · exact (Finset.inf'_le (f:=fun c => strategyErr S c x) (show i D∈T by simp [T])).trans
        (Metric.infDist_zero_of_mem hx).le
  · exact (W_inf_nonneg S hk hn).trans (W_inf_le_W S hk hn
      (fun c => (stableComponentSet_nonempty F c).image _) (by decide))
#print axioms sextic_arbitrary_norm_two

#print axioms SixLift.complete_output_arc_lengths

end
end StructureCompetition.Angular
