module

public import MeanPair.Metric

/-! MEAN-PAIR. Converting estimates to the two ordinary Euclidean coefficient errors with one constant on the whole compact set. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

def monicFace : Set Grid := {z | z.1 (Fin.last 16) = 1 ∧ z.2 (Fin.last 12) = 1}

lemma closed_monic : IsClosed monicFace := by
  have h₁ : Continuous (fun z : Grid => z.1 (Fin.last 16)) := by fun_prop
  have h₂ : Continuous (fun z : Grid => z.2 (Fin.last 12)) := by fun_prop
  exact (isClosed_eq h₁ continuous_const).inter (isClosed_eq h₂ continuous_const)

lemma monic_regular (x : Grid) (h : x ∈ monicFace) : Regular x :=
  ⟨h.1.trans_ne one_ne_zero,h.2.trans_ne one_ne_zero⟩

lemma lower_compact {K : Set Grid} (hK : IsCompact K)
    (h : ∀ y ∈ jointA, Regular y → cost y = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ M D : ℝ[X], Centered 16 M → Centered 12 D → point M D ∈ K →
      c*deficit M D ≤ jA M D := by
  obtain ⟨c,pos,h₁⟩ := lower_distance jointA_nonempty h
    (hK.inter_right closed_monic) (fun x hx => monic_regular x hx.2)
  let A := ‖encode.symm.toContinuousLinearMap‖+1
  have ha : 0 < A := by unfold A;positivity
  refine ⟨c/A,div_pos pos ha,?_⟩
  intro M D hm hd hx
  have hs : point M D ∈ monicFace := ⟨hm.coeff,hd.coeff⟩
  have eq := (h₁ _ ⟨hx,hs⟩).trans (joint_back _)
  rw [cost_point hm.toTop hd.toTop] at eq
  rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_comm (jA M D)]
  exact eq

lemma upper_euclidean :
    ∃ C' : ℝ, 0 < C' ∧ ∀ M D : ℝ[X], Centered 16 M → Centered 12 D →
      jA M D ≤ C'*deficit M D := by
  let A := ‖encode.toContinuousLinearMap‖+1
  have ha : 0 < A := by unfold A;positivity
  refine ⟨A*2,by positivity,?_⟩
  intro M D hm hd
  rw [mul_assoc]
  exact (transfer encode jointA_nonempty _).trans
    (mul_le_mul_of_nonneg_left (upper_distance hm hd) ha.le)

lemma euclidean_iff (M D : ℝ[X]) :
    jA M D = 0 ↔
    ∀ ε : ℝ, 0 < ε → ∃ f g : ℝ[X], Pair f g ∧ f.natDegree ≤ 16 ∧ g.natDegree ≤ 12 ∧
      dist (asEuclidean 16 (vec 16 M)) (asEuclidean 16 (vec 16 f)) < ε ∧
      dist (asEuclidean 12 (vec 12 D)) (asEuclidean 12 (vec 12 g)) < ε := by
  rw [jA,←mem_closure_iff_infDist_zero (jointA_nonempty.image encode),Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨_,⟨_,⟨f,g,hp,hf,hg,rfl⟩,rfl⟩,hd⟩ := h ε he
    rw [Prod.dist_eq,max_lt_iff] at hd
    exact ⟨f,g,hp,hf,hg,hd⟩
  intro h ε he
  obtain ⟨f,g,hp,hf,hg,hs⟩ := h ε he
  exact ⟨_,mem_image_of_mem encode (show point f g ∈ jointA from
    ⟨_,_,hp,hf,hg,rfl⟩),by rw [Prod.dist_eq,max_lt_iff];exact hs⟩

end
end MultiplicationBudget.MeanPair
