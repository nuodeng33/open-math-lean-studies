module

public import MeanPair.SquareRows

/-! MEAN-PAIR. A positive scalar root persists on an open neighborhood of the three prescribed rows. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

def equation (H : ℝ[X]) (t : Triple) (s : ℝ) :=
  (t 0+H.coeff 6*s)*(t 1+H.coeff 5*s)-2*s*(t 2+H.coeff 3*s)

lemma sq_center (H : ℝ[X]) (d e y : ℝ) :
    equation H (squareRows H 1 d e) (1+y) =
      y*(-2*residue H d e + y*(H.coeff 6*H.coeff 5-2*H.coeff 3)) := by
  simp [equation,squareRows,residue]
  ring

lemma crossing (h : residue H d e ≠ 0) :
    ∃ l k : ℝ, 0 < l ∧ l ≤ k ∧
      equation H (squareRows H 1 d e) l * equation H (squareRows H 1 d e) k < 0 := by
  let b := -2*residue H d e
  let c := H.coeff 6*H.coeff 5-2*H.coeff 3
  have hb : 0 < b^2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) h)
  have hc : ContinuousAt (fun t : ℝ => b^2-c^2*t^2) 0 := by fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < b^2-c^2*t^2 :=
    (hc.eventually (lt_mem_nhds (show 0 < b^2-c^2*(0:ℝ)^2 by simpa using hb))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,hs,hl,hu⟩ := (ht.and ((eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and self_mem_nhdsWithin)).exists
  have pos : 0 < t := hu
  refine ⟨1+(-t),1+t,by linarith,by linarith,?_⟩
  rw [sq_center,sq_center]
  convert neg_lt_zero.mpr (mul_pos (pow_pos pos 2) hs) using 1
  unfold b c
  ring

theorem positive_root (h : residue H d e ≠ 0) :
    ∀ᶠ t in 𝓝 (squareRows H 1 d e), ∃ s : ℝ, 0 < s ∧ equation H t s = 0 := by
  obtain ⟨l,k,hl,hk,he⟩ := crossing h
  have hc : Continuous (fun t => equation H t l * equation H t k) := by
    unfold equation;fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with t ht
  have ha : Continuous (equation H t) := by unfold equation;fun_prop
  have hz : 0 ∈ Set.uIcc (equation H t l) (equation H t k) := by
    change equation H t l * equation H t k < 0 at ht
    rcases mul_neg_iff.mp ht with h|h
    · exact Set.mem_uIcc.mpr (.inr ⟨h.2.le,h.1.le⟩)
    exact Set.mem_uIcc.mpr (.inl ⟨h.1.le,h.2.le⟩)
  obtain ⟨s,hs,eq⟩ := intermediate_value_uIcc ha.continuousOn hz
  rw [Set.uIcc_of_le hk] at hs
  exact ⟨s,hl.trans_le hs.1,eq⟩

end
end MultiplicationBudget.MeanPair
