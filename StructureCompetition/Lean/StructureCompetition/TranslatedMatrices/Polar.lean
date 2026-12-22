module

public import StructureCompetition.TranslatedMatrices.Positive

/-! Polarization on the moving orthogonal complement and the fixed complementary block. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {A B : Mat n} {W : Space n} {κ : ℝ} {d : ℕ} {x y : ℝ → Vec n}

lemma polar (h : A.IsSymm) (u v : Vec n) :
    pair A u v = (quad A (u+v)-quad A u-quad A v)/2 := by
  simp only [quad,pair_add_left,pair_add_right]
  rw [pair_symm h v u]
  ring

theorem mixed_zero (hs : A.IsSymm) (ha : Lower A κ) (hb : Lower B κ)
    (hk : 2*(d:ℝ) < κ) (hx : Lift d x) (hy : Lift d y)
    (hp : ∀ᶠ t in atTop, Perp (support (A+B)) (x t))
    (hq : ∀ᶠ t in atTop, Perp (support (A+B)) (y t)) :
    Tendsto (fun t => pair A (x t) (y t)) atTop (𝓝 0) := by
  have hz : ∀ᶠ t in atTop, Perp (support (A+B)) (x t + y t) := by
    filter_upwards [hp,hq] with t ht ht'
    intro w hw
    rw [add_dotProduct,ht _ hw,ht' _ hw,zero_add]
  have h := test_zero ha hb hk (hx.add hy) hz
  have h' := ((h.sub (test_zero ha hb hk hx hp)).sub (test_zero ha hb hk hy hq)).div_const 2
  simp_rw [polar hs (x _) (y _)]
  simpa only [sub_zero,zero_div] using h'

def block (A : Mat n) (W : Space n) (i j : Fin n) := pair A (row W i) (row W j)

lemma block_left (A : Mat n) {i : Fin n} (hi : i ∈ pivots W) (j : Fin n) :
    block A W i j = 0 := by
  rw [block,pair,row_zero (⟨i,hi⟩ : Index W),zero_dotProduct]

lemma block_right (A : Mat n) {j : Fin n} (hj : j ∈ pivots W) (i : Fin n) :
    block A W i j = 0 := by
  rw [block,pair,row_zero (⟨j,hj⟩ : Index W),mulVec_zero,dotProduct_zero]

lemma block_expand (A : Mat n) {u v : Vec n} (hu : Perp W u) (hv : Perp W v) :
    pair A u v = ∑ i, ∑ j, u i * v j * block A W i j := by
  conv_lhs => rw [← perp_expand hu,← perp_expand hv]
  rw [pair,sum_dotProduct,mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => pair_scale A _ _ _ _

theorem vanishes_of_block (h : ∀ i j, block A W i j = 0) : Vanishes W A := by
  intro u v hu hv
  simp [block_expand A hu hv,h]

end

end StructureCompetition.TranslatedMatrices
