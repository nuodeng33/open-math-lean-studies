module

public import O5Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Dimension-independent Lipschitz control of the actual centered
correlation. All norms are the Euclidean parameter radius. -/
open Real Set MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow
open scoped RealInnerProductSpace
namespace MAIS.SelectionGaussianQuantitative
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

omit [Group G] in
theorem coord_energy (p : Params I G) (a b c : G) :
    (∑ i, ((p.1 i a)^2 + (p.2.1 i b)^2 + (p.2.2 i c)^2)) ≤ normSq p := by
  unfold normSq networkSqNorm
  apply Finset.sum_le_sum
  intro i _
  unfold parameterSqNorm sqNorm
  have h (v : G → ℝ) (d : G) : (v d)^2 ≤ ∑ e, (v e)^2 :=
    Finset.single_le_sum (fun e _ => sq_nonneg (v e)) (Finset.mem_univ d)
  gcongr <;> apply h

omit [Group G] in
theorem gate_size (p : Params I G) (a b c : G) :
    (∑ i, (|p.1 i a| + |p.2.1 i b|)^2) ≤ 4*normSq p := by
  have h : (∑ i, (|p.1 i a| + |p.2.1 i b|)^2) ≤
      ∑ i, 4*((p.1 i a)^2 + (p.2.1 i b)^2 + (p.2.2 i c)^2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_abs (p.1 i a),sq_abs (p.2.1 i b),sq_nonneg (|p.1 i a|-|p.2.1 i b|),
      sq_nonneg (p.1 i a),sq_nonneg (p.2.1 i b),sq_nonneg (p.2.2 i c)]
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (coord_energy p a b c) (by norm_num))

omit [Group G] in
theorem out_size (p : Params I G) (a b c : G) : (∑ i, (p.2.2 i c)^2) ≤ normSq p := by
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => ?_) (coord_energy p a b c)
  nlinarith only [sq_nonneg (p.1 i a),sq_nonneg (p.2.1 i b)]

omit [Group G] in
theorem bilinear_size (p q : Params I G) (a b c : G) :
    ∑ i, (|p.1 i a| + |p.2.1 i b|) * |q.2.2 i c| ≤ 2 * radius p * radius q := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have h1 : sqrt (∑ i, (|p.1 i a|+|p.2.1 i b|)^2) ≤ 2*radius p := by
    rw [sqrt_le_left (by unfold radius;positivity),mul_pow,radius_sq]
    exact (gate_size p a b c).trans_eq (by norm_num)
  have h2 : sqrt (∑ i, |q.2.2 i c|^2) ≤ radius q := by
    simpa only [sq_abs, radius] using Real.sqrt_le_sqrt (out_size q a b c)
  exact mul_le_mul h1 h2 (sqrt_nonneg _) (by unfold radius;positivity)

omit [Group G] in
theorem raw_lip (p q : Params I G) (a b c : G) :
    |rawLogits p a b c - rawLogits q a b c| ≤
      2 * (radius p + radius q) * radius (p-q) := by
  have bound (i : I) :
      |p.2.2 i c * max 0 (p.1 i a + p.2.1 i b) -
        q.2.2 i c * max 0 (q.1 i a + q.2.1 i b)| ≤
      (|p.1 i a| + |p.2.1 i b|) * |(p-q).2.2 i c| +
        (|(p-q).1 i a| + |(p-q).2.1 i b|) * |q.2.2 i c| := by
    let u := p.1 i a + p.2.1 i b
    let v := q.1 i a + q.2.1 i b
    let A := p.2.2 i c
    let B := q.2.2 i c
    change |A * max 0 u - B * max 0 v| ≤ _
    rw [show A * max 0 u - B * max 0 v = (A-B)*max 0 u+B*(max 0 u-max 0 v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (le_max_left 0 u)]
    have hu : max 0 u ≤ |p.1 i a| + |p.2.1 i b| :=
      max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
        ((le_abs_self _).trans (abs_add_le _ _))
    have hv : |max 0 u - max 0 v| ≤ |(p-q).1 i a|+|(p-q).2.1 i b| := by
      rw [max_comm 0 u,max_comm 0 v]
      apply (abs_max_sub_max_le_abs u v 0).trans
      have Eq : u - v = (p-q).1 i a + (p-q).2.1 i b := by
        simp [u,v,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
        ring
      exact Eq.symm ▸ abs_add_le _ _
    have h1 := mul_le_mul_of_nonneg_left hu (abs_nonneg (A-B))
    have h2 := mul_le_mul_of_nonneg_left hv (abs_nonneg B)
    simpa [A,B,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,mul_comm] using add_le_add h1 h2
  unfold rawLogits networkLogits
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => bound i).trans ?_)
  rw [Finset.sum_add_distrib]
  have he : 2 * radius p * radius (p-q) + 2 * radius (p-q) * radius q =
      2 * (radius p+radius q)*radius (p-q) := by ring
  exact (add_le_add (bilinear_size p (p-q) a b c) (bilinear_size (p-q) q a b c)).trans_eq he

theorem correlation_lip (p q : Params I G) :
    |networkCorrelation p.1 p.2.1 p.2.2 - networkCorrelation q.1 q.2.1 q.2.2| ≤
      4*(radius p + radius q)*radius (p-q) := by
  let H := 2 * (radius p+radius q)*radius (p-q)
  have hH : 0 ≤ H := by unfold H radius; positivity
  have hc (a b : G) :
      |mean (rawLogits p a b) - mean (rawLogits q a b)| ≤ H := by
    have hcard : 0 < (Fintype.card G : ℝ) := by positivity
    unfold mean
    rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hcard,div_le_iff₀ hcard]
    have hs := Finset.abs_sum_le_sum_abs
      (fun c => rawLogits p a b c-rawLogits q a b c) Finset.univ
    refine hs.trans ((Finset.sum_le_sum (fun c _ => raw_lip p q a b c)).trans_eq ?_)
    simp [H,mul_comm]
  have hd (a b : G) :
      |MAIS.Decay.center (rawLogits p a b) (a*b) - MAIS.Decay.center (rawLogits q a b) (a*b)| ≤ 2*H := by
    unfold MAIS.Decay.center
    rw [sub_sub_sub_comm]
    have hraw : |rawLogits p a b (a*b) - rawLogits q a b (a*b)| ≤ H := raw_lip p q a b (a*b)
    exact (abs_sub _ _).trans ((add_le_add hraw (hc a b)).trans_eq (two_mul H).symm)
  rw [network_correlation_eq_centered_logits,network_correlation_eq_centered_logits]
  have hcard : 0 < (Fintype.card G : ℝ)^2 := by positivity
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hcard,div_le_iff₀ hcard]
  simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh : ∑ a : G, |∑ b, (MAIS.Decay.center (rawLogits p a b) (a*b) -
      MAIS.Decay.center (rawLogits q a b) (a*b))| ≤ ∑ _ : G, ∑ _ : G, 2*H := by
    exact Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => hd a b)
  refine hh.trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,H]
  ring

end
end MAIS.SelectionGaussianQuantitative
#print axioms MAIS.SelectionGaussianQuantitative.correlation_lip
