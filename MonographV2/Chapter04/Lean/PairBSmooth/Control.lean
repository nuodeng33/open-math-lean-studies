module

public import PairBSmooth.Render

/-! PAIR-CHARTS. Visible products control ordinary Euclidean output errors on compact subsets. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB PairBReal PairPrefix PairBBound PairLaurent Metric
open MeanPair (Smooth)

variable {u : Ordinary} {v : Data × Extra}

lemma smooth_primary (v : Data × Extra) :
    Smooth v (fun p : Data × Extra => primary p.1 p.2.1) := by
  have hp : ContDiffAt ℝ 1 (fun p : Data × Extra => p.1.1) v := by fun_prop
  have hm : ContDiffAt ℝ 1 (fun p : Data × Extra => arrange p.1.2 p.2.1) v := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [arrange] <;> fun_prop
  simp only [primary,completed,add_assoc,←emit_arrange]
  apply ((smooth_T hp).mul (smooth_H hp)).add
  intro i
  simp only [emit,finsetSum_coeff]
  exact ContDiffAt.sum (fun j _ =>
    ((smooth_col hp j).cmul (contDiffAt_pi.mp hm j)) i)

lemma smooth_render (v : Data × Extra) : ContDiffAt ℝ 1 render v := by
  have hp : ContDiffAt ℝ 1 (fun p : Data × Extra => p.1.1) v := by fun_prop
  have h₂ : Smooth v (fun p : Data × Extra =>
      secondary p.1.1 p.2.2.1 (fromVec 4 p.2.2.2)) :=
    (smooth_T hp).add (((smooth_H hp).cmul (by fun_prop)).add
      (smooth_read (n := 4) (fun p : Data × Extra => p.2.2.2) (by fun_prop)))
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr (fun i : Fin 21 => smooth_primary v i.val)
  exact contDiffAt_pi.mpr (fun i : Fin 13 => h₂ i.val)

lemma continuous_extra (h : regular u) : ContinuousAt extra u := by
  have hz := smooth_data h
  have hp : ContDiffAt ℝ 1 (fun y => (dataB y).1) u := by fun_prop
  obtain ⟨hg,hd⟩ := smooth_pair h
  have hD : Smooth u oldD := hd.sub (smooth_T hp)
  have hG : Smooth u oldG :=
    (hg.add ((MeanPair.smooth_fixed (X^15)).cmul (smooth_residue h))).sub
      ((smooth_T hp).mul (smooth_H hp))
  have hl : Smooth u low := hD.sub ((smooth_H hp).cmul (hD 8))
  have ho : ContDiffAt ℝ 1 (fun y => residualAux (dataB y).1 (oldG y)) u := by
    exact smooth_oldPart (smooth_readAll hp hG)
  exact ho.continuousAt.prodMk ((hD 8).continuousAt.prodMk
    (continuousAt_pi.mpr fun i => (hl i.val).continuousAt))

lemma compact_control {K : Set Ordinary} (hK : IsCompact K) (hs : ∀ x ∈ K, regular x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ K, ∀ z : Data, dist z (dataB u) ≤ 1 →
      dist (encode (render (z,extra u))) (encode (render (dataB u,extra u))) ≤
        L*dist z (dataB u) := by
  let f := fun v => encode (render v)
  have hc : IsCompact ((fun u => (dataB u,extra u)) '' K) :=
    hK.image_of_continuousOn (fun u hu => ((smooth_data (hs u hu)).continuousAt.prodMk
      (continuous_extra (hs u hu))).continuousWithinAt)
  have hd : LocallyLipschitzOn (cthickening 1 ((fun u => (dataB u,extra u)) '' K)) f := by
    intro v _
    obtain ⟨l,T,ht,hl⟩ := (show ContDiffAt ℝ 1 f v from
      encode.contDiff.contDiffAt.comp v (smooth_render v)).exists_lipschitzOnWith
    exact ⟨l,T,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  obtain ⟨L,hL⟩ := hd.exists_lipschitzOnWith_of_compact hc.cthickening
  refine ⟨L,L.coe_nonneg,?_⟩
  intro u hu z hz
  have hi : (dataB u,extra u) ∈ (fun u => (dataB u,extra u)) '' K := mem_image_of_mem _ hu
  have hd' : dist (z,extra u) (dataB u,extra u) = dist z (dataB u) :=
    by rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  have h₁ := mem_cthickening_of_dist_le _ _ 1 _ hi (hd'.trans_le hz)
  have h₂ := mem_cthickening_of_dist_le _ _ 1 _ hi (by rw [dist_self];norm_num)
  simpa only [hd'] using hL.dist_le_mul _ h₁ _ h₂

end
end MultiplicationBudget.PairBSmooth
