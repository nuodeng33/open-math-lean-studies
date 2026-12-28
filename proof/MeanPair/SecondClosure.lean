module

public import MeanPair.SecondExact

/-! MEAN-PAIR. Removing the residue guard by perturbing one ordinary cubic coefficient. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

lemma moved_residue (H : ℝ[X]) (d e t : ℝ) :
    residue (move H (X^3) t) d e = residue H d e+t := by
  norm_num [residue,move_coeff,coeff_X_pow]
  ring

lemma moved_square (H P : ℝ[X]) (t : ℝ) :
    (move H (X^3) t)^2+P = move (move (H^2+P) (2*H*X^3) t) (X^6) (t^2) := by
  simp only [move,smul_eq_C_mul,map_pow]
  ring

lemma moved_cross (H L Q : ℝ[X]) (t : ℝ) :
    move H (X^3) t*L+Q = move (H*L+Q) (X^3*L) t := by
  simp only [move,smul_eq_C_mul]
  ring

def secondPoint (H L P Q : ℝ[X]) := point (H^2+P) (H*L+Q)

lemma moved_continuous (H L P Q : ℝ[X]) :
    Continuous (fun t : ℝ => secondPoint (move H (X^3) t) L P Q) := by
  simp only [secondPoint,point,moved_square,moved_cross]
  apply Continuous.prodMk _ (move_cont _ _ _)
  apply continuous_pi
  intro i
  simp only [vec,move_coeff]
  fun_prop

lemma second_closure (hh : Centered 8 H) (hl : Centered 4 L)
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 6) :
    secondPoint H L P Q ∈ locus 8 8 := by
  have lim : Tendsto (fun t : ℝ => secondPoint (move H (X^3) t) L P Q)
      (𝓝[≠] (0:ℝ)) (𝓝 (secondPoint H L P Q)) := by
    simpa only [ContinuousWithinAt,move,zero_smul,add_zero] using
      (moved_continuous H L P Q).continuousWithinAt (x := 0) (s := {0}ᶜ)
  apply isClosed_closure.mem_of_tendsto lim
  filter_upwards [remove_one (residue H (L.coeff 2) (L.coeff 1))] with t ht
  have hH := move_center hh (q := X^3) (by rw [natDegree_X_pow];decide) t
  have exact₀ := second_exact hH hl hp hq (by rw [moved_residue];exact ht)
  apply subset_closure
  exact ⟨_,_,⟨_,exact₀⟩,(natDegree_add_le ..).trans (max_le hH.toTop.square.cap
    (hp.trans (by decide))), (natDegree_add_le ..).trans (max_le (hH.toTop.mul hl.toTop).cap
      (hq.trans (by decide))),rfl⟩

theorem second_attained (hm : Centered 16 M) (hd : Centered 12 D)
    (h : resB M = 0 ∧ resC M D = 0) : point M D ∈ locus 8 8 := by
  obtain ⟨H,L,P,Q,hh,hl,hp,hq,rfl,rfl⟩ := second_center hm hd h
  exact second_closure hh hl hp hq

end
end MultiplicationBudget.MeanPair
