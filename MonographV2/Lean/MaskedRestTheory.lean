import SignedGraphGlobalTail
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Only this *sum of absolute true omitted Hessian coefficients* is
majorized; the selected entries and all linear/signed-tail entries
retain their original interval semantics. -/
def maskedRest (M:Finset (ι×ι)) (H:ι→ι→ℝ):ℝ:=
  ∑ p∈(Finset.univ\M), |H p.1 p.2|

omit [Fintype κ] [DecidableEq κ] in
theorem maskedRest_nonneg (M:Finset (ι×ι)) (H:ι→ι→ℝ):0≤maskedRest M H:=by
  unfold maskedRest
  positivity

omit [Fintype κ] [DecidableEq κ] in
theorem complement_cross_sum (M:Finset (ι×ι)) (A B:ι→ℝ):
    (∑ p∈(Finset.univ\M),A p.1*B p.2)=
      (∑ i,A i)*(∑ j,B j)-∑ p∈M,A p.1*B p.2:=by
  have h:(∑ p∈(Finset.univ\M),A p.1*B p.2)+(∑ p∈M,A p.1*B p.2)=
      ∑ p:ι×ι,A p.1*B p.2:=Finset.sum_sdiff (Finset.subset_univ M)
  have ht:(∑ p:ι×ι,A p.1*B p.2)=(∑ i,A i)*(∑ j,B j):=by
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  linarith

omit [Fintype κ] [DecidableEq κ] in
theorem complement_cross_swap (M:Finset (ι×ι)) (A B:ι→ℝ):
    (∑ p∈(Finset.univ\M),A p.2*B p.1)=
      (∑ i,A i)*(∑ j,B j)-∑ p∈M,A p.2*B p.1:=by
  simpa only [mul_comm] using complement_cross_sum M B A

omit [Fintype κ] [DecidableEq κ] in
theorem maskedRest_add (M:Finset (ι×ι)) (x y: TaylorModel ι κ):
    maskedRest M (x.add y).H≤maskedRest M x.H+maskedRest M y.H:=by
  unfold maskedRest TaylorModel.add
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  exact abs_add_le _ _

omit [Fintype κ] [DecidableEq κ] in
theorem maskedRest_scale (M:Finset (ι×ι)) (x: TaylorModel ι κ) (c:ℝ):
    maskedRest M (x.smul c).H= |c| * maskedRest M x.H:=by
  unfold maskedRest TaylorModel.smul
  simp only [abs_mul,Finset.mul_sum]

/- Dimension-independent omitted-block update for the actual signed
Taylor multiplication. A symmetric mask gives equal selected cross sums;
the statement explicitly includes both, so any mask is sound. -/
omit [Fintype κ] in
theorem maskedRest_mulAt (M:Finset (ι×ι)) (x y: TaylorModel ι κ) (B0:ℝ) (f:κ)
    (A B:ι→ℝ) (Cx Cy Rx Ry:ℝ)
    (ha:∀ i,|x.a i|≤A i) (hb:∀ i,|y.a i|≤B i)
    (hc:|x.c|≤Cx) (hd:|y.c|≤Cy)
    (hrx:maskedRest M x.H≤Rx) (hry:maskedRest M y.H≤Ry):
    maskedRest M (x.mulAt y B0 f).H≤Cx*Ry+Cy*Rx+
      (((∑ i,A i)*(∑ j,B j)-∑ p∈M,A p.1*B p.2)+
       ((∑ i,A i)*(∑ j,B j)-∑ p∈M,A p.2*B p.1))/2:=by
  have hCx:0≤Cx:=(abs_nonneg _).trans hc
  have hCy:0≤Cy:=(abs_nonneg _).trans hd
  have hA:∀ i,0≤A i:=fun i=>(abs_nonneg _).trans (ha i)
  have hB:∀ i,0≤B i:=fun i=>(abs_nonneg _).trans (hb i)
  let U:Finset (ι×ι):=Finset.univ\M
  have hp:∀ p:ι×ι,
      |(x.mulAt y B0 f).H p.1 p.2|≤
        Cx*|y.H p.1 p.2|+Cy*|x.H p.1 p.2|+(A p.1*B p.2+A p.2*B p.1)/2:=by
    intro p
    change |x.c*y.H p.1 p.2+y.c*x.H p.1 p.2+
      (x.a p.1*y.a p.2+x.a p.2*y.a p.1)/2|≤_
    calc
      _ ≤ |x.c*y.H p.1 p.2+y.c*x.H p.1 p.2|+
        |(x.a p.1*y.a p.2+x.a p.2*y.a p.1)/2|:=abs_add_le _ _
      _ ≤ (|x.c*y.H p.1 p.2|+|y.c*x.H p.1 p.2|)+
        (|x.a p.1*y.a p.2|+|x.a p.2*y.a p.1|)/2:=by
          rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
          exact add_le_add (abs_add_le _ _) (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num))
      _ ≤ _:=by
        simp only [abs_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))
          (div_le_div_of_nonneg_right
            (add_le_add (mul_le_mul (ha p.1) (hb p.2) (abs_nonneg _) (hA p.1))
              (mul_le_mul (ha p.2) (hb p.1) (abs_nonneg _) (hA p.2))) (by norm_num))
  have hsum:maskedRest M (x.mulAt y B0 f).H≤
    ∑ p∈U,(Cx*|y.H p.1 p.2|+Cy*|x.H p.1 p.2|+(A p.1*B p.2+A p.2*B p.1)/2):=
    Finset.sum_le_sum fun p _=>hp p
  have hsumEq:
      (∑ p∈U,(Cx*|y.H p.1 p.2|+Cy*|x.H p.1 p.2|+(A p.1*B p.2+A p.2*B p.1)/2))=
        Cx*maskedRest M y.H+Cy*maskedRest M x.H+
          (((∑ i,A i)*(∑ j,B j)-∑ p∈M,A p.1*B p.2)+
           ((∑ i,A i)*(∑ j,B j)-∑ p∈M,A p.2*B p.1))/2:=by
    simp only [maskedRest,U,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [←Finset.sum_div,Finset.sum_add_distrib,complement_cross_sum,complement_cross_swap]
  rw [hsumEq] at hsum
  exact hsum.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hry hCx)
    (mul_le_mul_of_nonneg_left hrx hCy)) le_rfl)

#print axioms maskedRest_mulAt
end
end ChapterSixVolume
