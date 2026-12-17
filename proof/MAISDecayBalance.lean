module

public import MAISDecaySurface

@[expose] public section

/-! On the mixed face there is an exact global sum of nonnegative
terms: the softmax Bregman gap plus squared *vector* lift errors. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Filter Topology Set
open scoped Classical
variable {J : Type} [Fintype J] {C : J → Cell} {r : ℝ}

def residual (C : J → Cell) (p : Plane J) (j : J) (c : S5) :=
  p.2.2 j c - p.1 j * (C j).d c

def deviation (C : J → Cell) (p v : Plane J) :=
  ∑ j, (60 * (p.2.1 j * v.2.1 j) + ∑ c, residual C p j c * residual C v j c)

def reference (C : J → Cell) (x : J → S5 → ℝ) :=
  ∑ j, ∑ c, (C j).d c * x j c

def Balance (C : J → Cell) (r : ℝ) : Prop :=
  ∀ x, dataGrad (scores C (initial C)) (blocks C x) = -(2*r)*reference C x

omit [Fintype J] in
theorem residual_initial (C : J → Cell) : residual C (initial C) = 0 := by
  funext j c
  simp only [residual,initial,Cell.w,Cell.d,Pi.zero_apply]
  ring

theorem deviation_formula (hc : ∀ j, (C j).Regular) (p v : Plane J) :
    deviation C p v = penalty p v - reference C (deltaEff p v) := by
  unfold deviation penalty reference
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh (c : S5) : residual C p j c * residual C v j c =
      p.2.2 j c*v.2.2 j c - (C j).d c * deltaEff p v j c +
      (p.1 j*v.1 j)*((C j).d c*(C j).d c) := by
    unfold residual deltaEff
    ring
  simp only [hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Cell.d_sq (hc j)]
  ring

theorem deviation_self (hc : ∀ j, (C j).Regular) (p : Plane J) :
    deviation C p p = penalty p p - 2 * reference C (effective p) := by
  rw [deviation_formula hc]
  unfold reference
  simp only [deltaEff,effective,mul_add,Finset.sum_add_distrib,two_mul]

theorem deviation_nonneg (C : J → Cell) (p : Plane J) : 0 ≤ deviation C p p :=
  Finset.sum_nonneg fun _ _ => add_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem deviation_bounds (C : J → Cell) (p : Plane J) (j : J) :
    (p.2.1 j)^2 ≤ deviation C p p ∧ ∀ c, residual C p j c ^ 2 ≤ deviation C p p := by
  have hh := Finset.single_le_sum (f:=fun i =>
    60*(p.2.1 i * p.2.1 i) + ∑ c, residual C p i c * residual C p i c)
    (fun _ _ => add_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) (Finset.mem_univ j)
  refine ⟨le_trans ?_ hh,fun c => le_trans ?_ hh⟩
  · apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    nlinarith [sq_nonneg (p.2.1 j)]
  · apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (mul_self_nonneg _))
    rw [sq]
    exact Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ c)

theorem Balance.gap (hb : Balance C r) (hc : ∀ j, (C j).Regular) (p : Plane J) :
    restricted C r p - restricted C r (initial C) =
      dataGap (scores C (initial C)) (scores C p) + r * deviation C p p := by
  have hi : deviation C (initial C) (initial C) = 0 := by
    unfold deviation
    rw [residual_initial]
    simp [initial]
  rw [deviation_self hc] at hi
  unfold restricted dataGap
  rw [dataGrad_sub, show dataGrad (scores C (initial C)) (scores C p) =
      -(2*r)*reference C (effective p) from hb _,
    show dataGrad (scores C (initial C)) (scores C (initial C)) =
      -(2*r)*reference C (effective (initial C)) from hb _,
    deviation_self hc, sub_eq_zero.mp hi]
  ring

theorem Balance.upper (hb : Balance C r) (hc : ∀ j, (C j).Regular)
    {p v : Plane J} (hx : blocks C (deltaEff p v) = scores C p - scores C (initial C))
    (hd : deviation C p p ≤ 2 * deviation C p v) (hr : 0 ≤ r) :
    restricted C r p - restricted C r (initial C) ≤
      dataGrad (scores C p) (blocks C (deltaEff p v)) + 2*r*penalty p v := by
  rw [hb.gap hc]
  unfold dataGap
  rw [← hx,hb]
  have hu := dataGap_upper (scores C (initial C)) (scores C p)
  rw [← hx] at hu
  rw [deviation_formula hc p v] at hd
  linarith only [hu,mul_le_mul_of_nonneg_left hd hr]

#print axioms Balance.gap
#print axioms Balance.upper
end
end MAIS.CosetSelection
