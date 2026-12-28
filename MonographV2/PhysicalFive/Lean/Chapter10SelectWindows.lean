import Chapter10SelectCompact
import Chapter10SelectCertified

/-! Complete control of positive-gap compact ranges by the same selected
neighborhoods that give the local counts. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four
open MF25.Crossing44.Reconstructed
open MF25.FinitePair
open Transition45.Retained (Node embed pairIndex)
open Selection (Triple mask)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1300000

private theorem chart_swap (q : Config) (y v V : ℝ) (hv : v ≠ V) :
    chart q y v V = chart q y V v := by
  have slope : markSlope q y V v = markSlope q y v V := by
    rw [markSlope,markSlope,ite_eq_right hv,ite_eq_right hv.symm,← neg_sub V v,
      inv_neg,← neg_sub (mark q y V) (mark q y v),neg_smul,smul_neg,neg_neg]
  have left : mark q y v - v • markSlope q y v V =
      mark q y V - V • markSlope q y v V := by
    apply eq_sub_iff_add_eq.mpr
    rw [sub_add_eq_add_sub,add_sub_assoc,← sub_smul,markSlope,ite_eq_right hv,
      smul_inv_smul₀ (sub_ne_zero.mpr hv.symm),add_sub_cancel]
  unfold chart markedChart
  rw [slope,left,add_comm v V,mul_comm v V]

private theorem indices : ∀ a b : Fin 3, a ≠ b →
    let j := pairIndex {a,b}
    (left j = a ∧ right j = b) ∨ (left j = b ∧ right j = a) := by decide +kernel

variable (z : Roots) (r : AtRoot z) (I : Finset (Fin 3))

theorem controlled_pairs {U : Set Marks45.Chart}
    (op : IsOpen U) (inc : ∀ i : Node I, sites z (embed i) ∈ U) :
    ∀ᶠ d in 𝓝 (0:Triple), ∀ v V : ℝ, v < V → membership z I v → membership z I V →
      chart (current z r d) z.x0 v V ∈ U := by
  have contact (i : ↥I) : ∀ᶠ d in 𝓝 (0:Triple),
      chart (current z r d) z.x0 0 (finitePos z i.val) ∈ U := by
    have h : SevenActual.chart z.x0 0 (finitePos z i.val) ∈ U := inc (.inr i)
    exact (chart_near z r _ _ (Or.inl (finite_nonzero z i.val).symm)).eventually
      (op.eventually_mem h)
  have ordinary (s : ↥(I.powersetCard 2)) : ∀ᶠ d in 𝓝 (0:Triple),
      let j := pairIndex s.val
      chart (current z r d) z.x0 (finitePos z (left j)) (finitePos z (right j)) ∈ U := by
    let j := pairIndex s.val
    have h : SevenActual.chart z.x0 (finitePos z (left j)) (finitePos z (right j)) ∈ U :=
      inc (.inl (.inl s))
    have hn := (finite_pos_distinct z).ne (left_lt_right j).ne
    exact (chart_near z r _ _ (Or.inl hn)).eventually (op.eventually_mem h)
  filter_upwards [eventually_all.mpr contact,eventually_all.mpr ordinary] with d hc ho
  rintro v V lt (rfl | ⟨a,ha,rfl⟩) (rfl | ⟨b,hb,rfl⟩)
  · exact (lt_irrefl _ lt).elim
  · exact hc ⟨b,hb⟩
  · rw [chart_swap _ _ _ _ lt.ne]
    exact hc ⟨a,ha⟩
  have ne : a ≠ b := fun he => lt.ne (congrArg (finitePos z) he)
  have sub : ({a,b} : Finset (Fin 3)) ⊆ I := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | ei
    · exact ha
    exact (Finset.mem_singleton.mp ei).symm ▸ hb
  have size : ({a,b} : Finset (Fin 3)).card = 2 := by simp [ne]
  let j := pairIndex {a,b}
  have ok : chart (current z r d) z.x0 (finitePos z (left j)) (finitePos z (right j)) ∈ U :=
    ho ⟨{a,b},Finset.mem_powersetCard.mpr ⟨sub,size⟩⟩
  rcases (show (left j = a ∧ right j = b) ∨ (left j = b ∧ right j = a) from
    indices a b ne) with e | e
  · rw [e.1,e.2] at ok
    exact ok
  rw [e.1,e.2] at ok
  rw [chart_swap _ _ _ _ lt.ne]
  exact ok

/-- The outer universal quantifier over K comes after the choice of the
new center. No common bound on the original, unrestricted fiber is used. -/
theorem selected_compact {U : Set Marks45.Chart}
    (op : IsOpen U) (inc : ∀ i : Node I, sites z (embed i) ∈ U) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ K : Set Marks45.Chart, IsCompact K →
      (∀ a ∈ K, 0 < discriminant a) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ᶠ p in 𝓝 ((0:TableEntries), nil (cubicTarget (current z r (mask I t)) z.x0)),
        ∀ a ∈ K, model p.1 a = p.2 →
        (dist (shape 0 a) Transition45.centralShape ≤ ε ∨
          dist (shape p.1 a) Transition45.centralShape ≤ ε) →
        a ∈ U ∧ Strict a ∧ a.1 0 ≠ 0 := by
  have h0 : mask I 0 = 0 := by funext i; simp [mask]
  have hm : Tendsto (mask I) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (mask I) (𝓝 0) (𝓝 0) := by
      simpa only [h0] using ((Selection.mask_continuous I).continuousAt (x:=0)).tendsto
    exact h'.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,hm.eventually (controlled_pairs z r I op inc),
    hm.eventually (current_ok z r)] with t ht ho he
  exact fun _ kc kh => compact_exhaust _ z r I ht.ne' he kc kh op ho

#print axioms selected_compact
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
