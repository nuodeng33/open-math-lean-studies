module
public import RollingFourier.RollingTree
public import RollingFourier.EmpiricalProjection

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset OriginalOuter
noncomputable section

lemma retained_weighted_average {A : Type} [Fintype A] [DecidableEq A] (S : Finset A) (f : A→ℝ) :
    (∑ i : A, retainedWeight S i*f i) = ∑ i : S, prefixWeight i*f i.val := by
  classical
  unfold retainedWeight prefixWeight
  simp only [Fintype.card_coe,ite_mul,zero_mul]
  rw [← sum_filter,show univ.filter (fun i=>i∈S)=S from by ext i; simp,← sum_coe_sort]

lemma retained_out_atom {M : Law} (r : RetainedLevel M) (z : ℤ) :
    OriginalOuter.atom r.out.w r.out.x z=OriginalOuter.atom (retainedWeight r.S) r.sample z := by
  have H := retained_weighted_average r.S (fun i=>if r.sample i=z then (1:ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at H
  exact H.symm

lemma retained_out_set_mass {M : Law} (r : RetainedLevel M) (U : Finset ℤ) :
    setMass r.out.w r.out.x U=setMass (retainedWeight r.S) r.sample U := by
  have H := retained_weighted_average r.S (fun i=>if r.sample i∈U then (1:ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at H
  exact H.symm

lemma retained_out_pair_atom {M : Law} (r : RetainedLevel M) (z : ℤ) :
    OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z =
      OriginalOuter.atom (prodWeight (retainedWeight r.S) (retainedWeight r.S))
        (fun p=>r.sample p.1+r.sample p.2) z := by
  classical
  unfold OriginalOuter.atom Law.combine RetainedLevel.out retainedLaw prodWeight
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  let f := fun i j : Fin r.T => if r.sample i+r.sample j=z then (1:ℝ) else 0
  have H (u v : ℝ) (h : Prop) [Decidable h] : (if h then u*v else 0)=u*(v*(if h then (1:ℝ) else 0)) := by
    by_cases hh : h <;> simp [hh]
  simp_rw [H]
  simp_rw [← mul_sum]
  have H' (i : Fin r.T) : (∑ j : Fin r.T, retainedWeight r.S j*f i j)=∑ j : r.S, prefixWeight j*f i j.val :=
    retained_weighted_average r.S (f i)
  change (∑ i : r.S, prefixWeight i*(∑ j : r.S, prefixWeight j*f i.val j.val)) =
    ∑ i : Fin r.T, retainedWeight r.S i*(∑ j : Fin r.T, retainedWeight r.S j*f i j)
  simp_rw [H']
  exact (retained_weighted_average r.S (fun i=>∑ j : r.S, prefixWeight j*f i j.val)).symm

/-- Actual chosen prefix pair check propagates exactly the claimed
next-step proposal cap. -/
theorem retained_out_selfconv_bound {M : Law} (r : RetainedLevel M)
    (B a : ℝ) (hB : 2≤B) (ha : 0<a) (he : r.eps≤0.0001)
    (hprefix : ∀ z, OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T→ℝ) prefixWeight)
      (fun p=>r.sample p.1+r.sample p.2) z≤(B+0.003)/a) :
    ∀ z, OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z≤1.01*B/a := by
  intro z
  rw [retained_out_pair_atom]
  have H := retained_pair_atom_le_scaled r.S r.pos r.rejected (by simpa using r.length_eq) r.sample z
  have hε : 0≤r.eps := by unfold RetainedLevel.eps; positivity
  exact H.trans ((mul_le_mul_of_nonneg_left (hprefix z) (by positivity)).trans (retained_selfconv_rate B a r.eps hB ha hε he))
end
end MultiplicationBudget.RollingFourier
