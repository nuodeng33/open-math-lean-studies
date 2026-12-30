import FuseEdge

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t d : I → ℝ}

def value (d s t : I → ℝ) (i : I) := s i * t i - (d i)^2

def permits (E : I → I → Prop) (d s t : I → ℝ) :=
  ∀ i j, E i j → (s i - s j)*(t i - t j) ≤ (d i + d j)^2

omit [Fintype I] in
theorem scaled {i j : I} (ha : 0 < s i) (hb : s j < 0) :
    (s i-s j)^2 * bond s (value d s t) i j =
      -slack (s i) (s j) (t i-t j) (d i) (d j) := by
  have hn := (sub_pos.mpr (lt_trans hb ha)).ne'
  unfold bond value slack
  field_simp
  ring

omit [Fintype I] in
theorem nonpositive (hp : bipolar E s) (hh : permits E d s t)
    (i j : I) (h : E i j) : bond s (value d s t) i j ≤ 0 := by
  obtain ⟨ha,hb⟩ := hp.2 _ _ h
  have hv := sq_pos_of_ne_zero (sub_pos.mpr (lt_trans hb ha)).ne'
  apply le_of_mul_le_mul_left _ hv
  rw [scaled ha hb,mul_zero,neg_nonpos]
  exact residual ha hb (hh i j h)

variable [Nontrivial I]
theorem exact_edges (hd : twoLayers E) (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hm : stable E (fun i => w i*s i)) (hp : permits E d s t)
    (ht : 0 ≤ ∑ i, w i * value d s t i) :
    (∑ i, w i * value d s t i) = 0 ∧
    ∀ i j, E i j → (s i-s j)*(t i-t j) = (d i+d j)^2 ∧ s j*d i + s i*d j = 0 := by
  have hb := signs hd hw hm
  have hv := nonpositive hb hp
  refine ⟨le_antisymm (below hb h1 hm hv) ht,?_⟩
  intro i j h
  obtain ⟨ha,hb'⟩ := hb.2 _ _ h
  apply residual_zero ha hb' (hp _ _ h)
  have hq := scaled (t := t) (d := d) ha hb'
  rw [exposed hb h1 hm hv ht i j h,mul_zero,eq_comm,neg_eq_zero] at hq
  exact hq

end
end ExactEdges
