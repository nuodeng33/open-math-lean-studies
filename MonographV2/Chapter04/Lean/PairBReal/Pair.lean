module

public import PairBReal.Trial

/-! PAIR-CHARTS. Both directions connecting actual five-product readouts and the affine chart before closure. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

lemma Fits.real (h : Fits y G D) (hy : y ∈ realized) : Pair G D := by
  obtain ⟨hn,b,k,hk⟩ := hy
  have hfg := recorded y.1 (readInput y b k) b (y.2.1 0) (y.2.1 1)
  rw [record_id hk] at hfg
  let f := left y.1 (readInput y b k)
  let g := right y.1 b (y.2.1 0) (y.2.1 1)
  have he : G-f*g ∈ V y.1 := by simpa [f,g] using (V y.1).sub_mem h.1 hfg
  refine ⟨addRow (V y.1) (f*g),(V_grow y.1 hn).step (left_mem _ _)
    (U_le_V _ (right_mem _ _ _ _)),?_,?_⟩
  · simpa using (addRow (V y.1) (f*g)).add_mem (oldRow he) (newRow _ _)
  exact oldRow (by simpa using (V y.1).add_mem (U_le_V y.1 h.2) (T_mem y.1))

lemma restore_left (hf : f ∈ V p) (hm : Head 12 f) :
    ∃ u : Four, ∃ d : ℝ, f = left p u + C d := by
  have hr := high_rep (cap_U p) hf (by rw [hm.degree];decide) hm.monic (T_head p).monic
  obtain ⟨Y,hy,z,eq⟩ := splitRow hr
  obtain ⟨r,s,t,v,rfl⟩ := low_form hy
  refine ⟨![z,r,s-r*p 0,t-r*p 1],v,?_⟩
  rw [sub_eq_iff_eq_add.mp eq]
  simp [left,operand,L,quart,shiftRows,smul_eq_C_mul]
  ring

lemma restore_right (hg : g ∈ U p) (hm : Head 8 g) :
    ∃ b c f d : ℝ, g = right p b c f + C d := by
  have hr := high_rep grow_E.cap hg (by rw [hm.degree];decide) hm.monic (H_head p).monic
  obtain ⟨r,s,t,v,eq⟩ := low_form hr
  refine ⟨r,s-r*(p 0+p 2),t-r*(p 1+p 3),v,?_⟩
  rw [sub_eq_iff_eq_add.mp eq]
  simp [right,Lp,L,quart,shiftRows]
  ring

lemma absorb (hf : f ∈ V p) (hg : g ∈ U p) (a b : ℝ) :
    (f+C a)*(g+C b)-f*g ∈ V p := by
  have h := (V p).add_mem ((V p).add_mem (cMul b hf)
    (cMul a (U_le_V p hg))) (const_mem (E_le_V p oneE) (a*b))
  rw [map_mul] at h
  convert h using 1
  ring

theorem normalized_fits (h : Pair G D) (hg : Head 20 G) (hd : Head 12 D) :
    ∃ y, Fits y G D ∧ ∃ b k, exactTrial y b k := by
  obtain ⟨p,hD,f,hf,g,hg',hm,hn,hG⟩ := normalizedB h hg hd
  obtain ⟨u,a,rfl⟩ := restore_left hf hm
  obtain ⟨b,c,d,e,rfl⟩ := restore_right hg' hn
  refine ⟨record p u b c d,⟨?_,hD⟩,b,u 1,record_trial ..⟩
  have hfg := (V p).add_mem ((V p).add_mem hG
    (absorb (left_mem p u) (right_mem p b c d) a e)) (recorded p u b c d)
  change G - completed (record p u b c d) ∈ V p
  simpa using hfg

end
end MultiplicationBudget.PairBReal
