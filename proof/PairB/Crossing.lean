module

public import PairB.Finite

/-! A simple change of sign gives real solutions at arbitrarily small positive parameters. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

def Crosses (g : ℝ × ℝ → ℝ) (a : ℝ) :=
  ∃ h : ℝ → ℝ, ContinuousAt h a ∧ h a ≠ 0 ∧ ∀ u, g (0,u) = (u-a)*h u

lemma Crosses.ends {g : ℝ × ℝ → ℝ} {a δ : ℝ} (h : Crosses g a) (hd : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d < δ ∧ g (0,a-d)*g (0,a+d)<0 := by
  obtain ⟨f,hf,ne,eq⟩ := h
  have cont : ContinuousAt (fun t : ℝ => f (a-t) * f (a+t)) 0 := by
    apply ContinuousAt.mul
    · exact (show ContinuousAt f (a-0) by simpa).comp (continuousAt_const.sub continuousAt_id)
    exact (show ContinuousAt f (a+0) by simpa).comp (continuousAt_const.add continuousAt_id)
  have pos : 0 < f (a-0) * f (a+0) := by
    rw [sub_zero,add_zero,←sq]
    exact sq_pos_of_ne_zero ne
  obtain ⟨d,⟨lt,hp⟩,hi⟩ := (((gt_mem_nhds hd).and
    (cont.eventually (lt_mem_nhds pos))).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) |>.and self_mem_nhdsWithin).exists
  have hd' : 0 < d := hi
  refine ⟨d,hd',lt,?_⟩
  rw [eq,eq,show (a-d-a)*f (a-d)*((a+d-a)*f (a+d)) =
      -(d^2*(f (a-d)*f (a+d))) by ring]
  exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hd') hp)

lemma local_root {g : ℝ × ℝ → ℝ} {a δ : ℝ} (h : Crosses g a) (hd : 0 < δ)
    (hg : ∀ z : ℝ × ℝ, dist z (0,a) < δ → ContinuousAt g z) :
    ∃ z : ℝ × ℝ, 0 < z.1 ∧ dist z (0,a) < δ ∧ g z = 0 := by
  obtain ⟨d,pd,sd,cross⟩ := h.ends hd
  have near (t u : ℝ) (ht : |t| < δ) (hu : u ∈ Icc (a-d) (a+d)) :
      dist (t,u) (0,a) < δ := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,Real.dist_eq]
    exact ⟨ht,abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have ord : a-d ≤ a+d := by linarith
  have cont (u : ℝ) (hu : u ∈ Icc (a-d) (a+d)) :
      ContinuousAt (fun t => g (t,u)) 0 :=
    (hg _ (near 0 u (by simpa) hu)).comp (f := fun t : ℝ => (t,u)) (continuousAt_id.prodMk continuousAt_const)
  have hc := (cont _ (left_mem_Icc.mpr ord)).mul (cont _ (right_mem_Icc.mpr ord))
  have ev : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ ∧ g (t,a-d)*g (t,a+d) < 0 :=
    (continuousAt_id.abs.eventually (gt_mem_nhds (by simpa : |(0:ℝ)| < δ))).and
      (hc.eventually (gt_mem_nhds cross))
  obtain ⟨t,⟨st,hs⟩,pt⟩ := ((ev.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have ct : ContinuousOn (fun u => g (t,u)) (Icc (a-d) (a+d)) := by
    intro u hu
    exact ((hg _ (near t u st hu)).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hh : (0:ℝ) ∈ (fun u => g (t,u)) '' Icc (a-d) (a+d) := by
    rcases mul_neg_iff.mp hs with h|h
    · exact intermediate_value_Icc' ord ct ⟨h.2.le,h.1.le⟩
    exact intermediate_value_Icc ord ct ⟨h.1.le,h.2.le⟩
  obtain ⟨u,hu,he⟩ := hh
  exact ⟨(t,u),pt,near t u st hu,he⟩

end
end MultiplicationBudget.PairB
