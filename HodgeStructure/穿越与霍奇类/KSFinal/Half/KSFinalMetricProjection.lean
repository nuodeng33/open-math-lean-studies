import KSFinalMetric

namespace KSFinal
noncomputable section
open Forms
variable {K N I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] [DecidableEq N]

namespace Family
variable (F : Family K I (Square K N))


theorem different [DecidableEq I] (G : Energy K (Square K N))
    (J : Adjoint K (Square K N)) (hg : F.Adapted J G)
    (x y : Square K N) (s t : Finset I) (hx : F.signs s x) (hy : F.signs t y) (h : s ≠ t) :
    G.B x y = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
  have he := hg.invariant i x y
  rw [hx,hy] at he
  by_cases hm : i ∈ s
  · have ht : i ∉ t := fun ha => hi ⟨fun _ => ha,fun _ => hm⟩
    rw [ite_eq_left hm,ite_eq_right ht,map_neg,LinearMap.neg_apply] at he
    linarith
  · have ht : i ∈ t := Classical.byContradiction fun ha =>
      hi ⟨fun a => (hm a).elim,fun a => (ha a).elim⟩
    rw [ite_eq_right hm,ite_eq_left ht,map_neg] at he
    linarith

variable [DecidableEq I] [Fintype I] [Invertible (2:K)]
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
    (G : Energy K (Square K N)) (hg : F.Adapted (adjoint C hc) G)

include hf hd hn hg

theorem perpendicular (j i : I) (hij : i ≠ j) (x : Square K N) :
    G.B (F.E i) (x - (eraseAxis F j).proj (tr K N) x) = 0 := by
  let P := (eraseAxis F j).proj (tr K N)
  let H := (adjoint C hc).mask
  have hp : P * H = P := (eraseAxis F j).proj_mask (adjoint C hc) (fun i => hf i.val)
    (tr K N) Matrix.trace_mul_comm (adjoint_trace C hc)
  have ha := fun i => (adjoint_fixed C hc _).mp (hf i)
  have hh : ∀ y, y ∈ LinearMap.ker ((G.B (F.E i)).comp (1-P)) := by
    apply signs_span F.τ F.τ_involution F.τ_commute
    intro s y hy
    have hm := F.signs_mask (adjoint C hc) hf s y hy
    have he := target_value F C hc ha hn hd j s _ hm ((adjoint C hc).mask_image y)
    change P (H y) = if s.card=8 ∧ j ∈ s then H y else 0 at he
    rw [← mul_apply_eq_comp,hp] at he
    rw [LinearMap.mem_ker]
    change G.B (F.E i) (y-P y) = 0
    rw [he,map_sub]
    split
    · unfold H
      rw [hg.mask _ _ (hf i),sub_self]
    · rename_i hs
      have hd' : Finset.univ.erase i ≠ s := by
        intro hc'
        apply hs
        rw [←hc',Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hd]
        exact ⟨rfl, Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩⟩
      rw [map_zero,sub_zero]
      exact F.different G _ hg _ _ _ _ (F.axis_sign i) hy hd'
  exact LinearMap.mem_ker.mp (hh x)

theorem orthogonal_eight (j : I) :
    G.orthogonal ((eraseAxis F j).proj (tr K N)) := by
  intro x
  let y := x - (eraseAxis F j).proj (tr K N) x
  change G.B ((eraseAxis F j).proj _ x) y = _
  rw [proj_val,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,LinearMap.smul_apply]
  have h : G.B ((eraseAxis F j).E i) y = 0 :=
    F.perpendicular C hc hf hd hn G hg j i.val (Finset.mem_erase.mp i.property).1 x
  rw [h,smul_zero]

end Family

end
end KSFinal
