import FuseWindow

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t d : I → ℝ}

def safe (E : I → I → Prop) (s t d : I → ℝ) :=
  ∀ i j, E i j → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    0 ≤ loss p (d i) (d j) ((s i-s j)*(t i-t j))

omit [Fintype I] in
theorem check_all (hd : ∀ i, 0 ≤ d i) :
    safe E s t d ↔ permits E d s t :=
  ⟨fun h i j he => (all_proportions (hd i) (hd j)).mp (h i j he),
    fun h i j he => (all_proportions (hd i) (hd j)).mpr (h i j he)⟩

omit [Fintype I] in
theorem zero_price {a b x u v : ℝ} (ha : 0 < a) (hb : b < 0)
    (he : (a-b)*x = (u+v)^2) (hu : b*u+a*v = 0) :
    loss (-b/(a-b)) u v ((a-b)*x) = 0 := by
  rw [square_split,he,sub_self,mul_zero,add_zero]
  have hn := (sub_pos.mpr (hb.trans ha)).ne'
  have hz : (-b/(a-b))*u - (1 - -b/(a-b))*v = 0 := by
    field_simp
    linarith
  rw [hz]
  norm_num

variable [Nontrivial I]

theorem any_pair (hd : twoLayers E) (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hm : stable E (fun i => w i*s i)) (hu : ∀ i, 0 ≤ d i)
    (hp : safe E s t d) (ht : 0 ≤ ∑ i, w i * value d s t i) :
    (∑ i, w i * value d s t i) = 0 ∧
    ∀ i j, E i j →
      (s i-s j)*(t i-t j) = (d i+d j)^2 ∧ s j*d i + s i*d j = 0 ∧
      loss (-(s j)/(s i-s j)) (d i) (d j) ((s i-s j)*(t i-t j)) = 0 := by
  obtain ⟨he,hb⟩ := exact_edges hd hw h1 hm ((check_all hu).mp hp) ht
  refine ⟨he,fun i j hij => ?_⟩
  obtain ⟨ha,hb'⟩ := (signs hd hw hm).2 i j hij
  obtain ⟨hh,hg⟩ := hb i j hij
  exact ⟨hh,hg,zero_price ha hb' hh hg⟩

end
end ExactEdges
