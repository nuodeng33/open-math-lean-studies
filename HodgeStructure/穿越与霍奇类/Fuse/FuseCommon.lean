import FusePrice
import Mathlib.Analysis.Real.Sqrt

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t d : I → ℝ}
variable [Nontrivial I]
theorem common_loss {Q : ℝ} (hq : 0 ≤ Q) (hd : twoLayers E) (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) (hm : stable E (fun i => w i*s i))
    (hp : ∀ i j, E i j → (s i-s j)*(t i-t j) ≤ 4*Q)
    (ht : Q ≤ ∑ i, w i*(s i*t i)) :
    (∑ i, w i*(s i*t i)) = Q ∧
    ∀ i j, E i j → (s i-s j)*(t i-t j) = 4*Q ∧ (0 < Q → s i + s j = 0) := by
  let g := Real.sqrt Q
  have hg : g^2 = Q := Real.sq_sqrt hq
  have h2 : (g+g)^2 = 4*Q := by nlinarith
  have ht' : (∑ i, w i * value (fun _ => g) s t i) = (∑ i, w i*(s i*t i))-Q := by
    simp only [value,hg,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul]
  have hq' : permits E (fun _ => g) s t := by
    intro i j he; rw [h2]; exact hp _ _ he
  have hl := exact_edges hd hw h1 hm hq' (ht'.symm ▸ sub_nonneg.mpr ht)
  refine ⟨sub_eq_zero.mp (ht'.symm.trans hl.1),?_⟩
  intro i j he
  obtain ⟨h3,h4⟩ := hl.2 i j he
  refine ⟨h3.trans h2,fun hv => ?_⟩
  have h5 : g ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  rw [← add_mul,add_comm] at h4
  exact (mul_eq_zero.mp h4).resolve_right h5

end
end ExactEdges
