import PhysicalGap
namespace MF25.ChapterSix.HistoryJets
open Polynomial Set MF25.ChapterSix.Quartic Metric
noncomputable section
namespace Dilation55
set_option maxRecDepth 4096
private def weightInput : ℕ → ℕ → ℕ
  | 1,_=>1 | 2,_=>2 | 3,0=>4 | 3,_=>2 | 4,0=>6 | 4,_=>1
  | 5,_=>7 | 6,_=>14 | 7,_=>14 | 8,_=>28 | 9,_=>56 | _,_=>0
/-- The retained 21-pivot is a difference of two unscaled 28-products.
Its *dilation* weight is 28, distinct from its actual polynomial degree. -/
private def inWeight (d:ℕ) := if d=21 then 28 else d
def transform (r:ℝ) (v:Params) : Params :=
  fun g i d=>r^(weightInput g i-inWeight d)*v g i d
private structure H (r:ℝ) (d:ℕ) (p q:Pol) : Prop where
  eqn : q.comp (C r * X) = C (r^d)*p
private theorem hX (r:ℝ) : H r 1 X X := by constructor; simp
private theorem hOne (r:ℝ) : H r 0 1 1 := by constructor; simp
private theorem hParam (r:ℝ) (v:Params) (g i d:ℕ) :
    H r (weightInput g i-inWeight d) (C (v g i d)) (C (transform r v g i d)) := by
  constructor; simp [transform]
private theorem ha {r:ℝ} {d:ℕ} {p q P Q:Pol} (a:H r d p P) (b:H r d q Q) :
    H r d (p+q) (P+Q) := by constructor; rw [add_comp,a.eqn,b.eqn,mul_add]
private theorem hs {r:ℝ} {d:ℕ} {p q P Q:Pol} (a:H r d p P) (b:H r d q Q) :
    H r d (p-q) (P-Q) := by constructor; rw [sub_comp,a.eqn,b.eqn,mul_sub]
private theorem hm {r:ℝ} {d e:ℕ} {p q P Q:Pol} (a:H r d p P) (b:H r e q Q) :
    H r (d+e) (p*q) (P*Q) := by constructor; rw [mul_comp,a.eqn,b.eqn,pow_add,map_mul];ring
private theorem hQuad (r:ℝ) (v:Params) : H r 2 (quad v) (quad (transform r v)) :=
  hm (ha (hX r) (hParam r v 1 0 0)) (ha (hX r) (hParam r v 1 1 0))
private theorem hAffine (r:ℝ) (v:Params) (i:ℕ) : H r 2 (affine v i) (affine (transform r v) i) :=
  ha (hParam r v 2 i 0) (hm (hParam r v 2 i 1) (hX r))
private theorem hQuart (r:ℝ) (v:Params) : H r 4 (quart v) (quart (transform r v)) :=
  hm (ha (hQuad r v) (hAffine r v 0)) (ha (hQuad r v) (hAffine r v 1))
open Tilt55
private theorem hp6 (r:ℝ) (v:Params) : H r 6 (Tilt55.p6 v) (Tilt55.p6 (transform r v)) :=
  (hm (ha (hQuart r v) (ha (ha (hm (hParam r v 3 0 0) (hOne r)) (hm (hParam r v 3 0 1) (hX r))) (hm (hParam r v 3 0 2) (hQuad r v)))) (ha (hQuad r v) (ha (hm (hParam r v 3 1 0) (hOne r)) (hm (hParam r v 3 1 1) (hX r)))))
private theorem hp7 (r:ℝ) (v:Params) : H r 7 (Tilt55.p7 v) (Tilt55.p7 (transform r v)) :=
  (hm (ha (hp6 r v) (ha (ha (ha (hm (hParam r v 4 0 0) (hOne r)) (hm (hParam r v 4 0 1) (hX r))) (hm (hParam r v 4 0 2) (hQuad r v))) (hm (hParam r v 4 0 4) (hQuart r v)))) (ha (hX r) (hm (hParam r v 4 1 0) (hOne r))))
private theorem hp14 (r:ℝ) (v:Params) : H r 14 (Tilt55.p14 v) (Tilt55.p14 (transform r v)) :=
  (hm (ha (hp7 r v) (ha (ha (ha (ha (hm (hParam r v 5 0 0) (hOne r)) (hm (hParam r v 5 0 1) (hX r))) (hm (hParam r v 5 0 2) (hQuad r v))) (hm (hParam r v 5 0 4) (hQuart r v))) (hm (hParam r v 5 0 6) (hp6 r v)))) (ha (hp7 r v) (ha (ha (ha (ha (hm (hParam r v 5 1 0) (hOne r)) (hm (hParam r v 5 1 1) (hX r))) (hm (hParam r v 5 1 2) (hQuad r v))) (hm (hParam r v 5 1 4) (hQuart r v))) (hm (hParam r v 5 1 6) (hp6 r v)))))
private theorem hp28 (r:ℝ) (v:Params) : H r 28 (Tilt55.p28 v) (Tilt55.p28 (transform r v)) :=
  (hm (ha (hp14 r v) (ha (ha (ha (ha (ha (hm (hParam r v 6 0 0) (hOne r)) (hm (hParam r v 6 0 1) (hX r))) (hm (hParam r v 6 0 2) (hQuad r v))) (hm (hParam r v 6 0 4) (hQuart r v))) (hm (hParam r v 6 0 6) (hp6 r v))) (hm (hParam r v 6 0 7) (hp7 r v)))) (ha (hp14 r v) (ha (ha (ha (ha (ha (hm (hParam r v 6 1 0) (hOne r)) (hm (hParam r v 6 1 1) (hX r))) (hm (hParam r v 6 1 2) (hQuad r v))) (hm (hParam r v 6 1 4) (hQuart r v))) (hm (hParam r v 6 1 6) (hp6 r v))) (hm (hParam r v 6 1 7) (hp7 r v)))))
private theorem hp21 (r:ℝ) (v:Params) : H r 28 (Tilt55.p21 v) (Tilt55.p21 (transform r v)) :=
  (hs (hm (ha (hp14 r v) (ha (ha (ha (ha (ha (hm (hParam r v 7 0 0) (hOne r)) (hm (hParam r v 7 0 1) (hX r))) (hm (hParam r v 7 0 2) (hQuad r v))) (hm (hParam r v 7 0 4) (hQuart r v))) (hm (hParam r v 7 0 6) (hp6 r v))) (hm (hParam r v 7 0 7) (hp7 r v)))) (ha (hp14 r v) (ha (ha (ha (ha (ha (hm (hParam r v 7 1 0) (hOne r)) (hm (hParam r v 7 1 1) (hX r))) (hm (hParam r v 7 1 2) (hQuad r v))) (hm (hParam r v 7 1 4) (hQuart r v))) (hm (hParam r v 7 1 6) (hp6 r v))) (hm (hParam r v 7 1 7) (hp7 r v))))) (hp28 r v))
private theorem hp56 (r:ℝ) (v:Params) : H r 56 (Tilt55.p56 v) (Tilt55.p56 (transform r v)) :=
  (hm (ha (hp28 r v) (ha (ha (ha (ha (ha (ha (ha (hm (hParam r v 8 0 0) (hOne r)) (hm (hParam r v 8 0 1) (hX r))) (hm (hParam r v 8 0 2) (hQuad r v))) (hm (hParam r v 8 0 4) (hQuart r v))) (hm (hParam r v 8 0 6) (hp6 r v))) (hm (hParam r v 8 0 7) (hp7 r v))) (hm (hParam r v 8 0 14) (hp14 r v))) (hm (hParam r v 8 0 21) (hp21 r v)))) (ha (hp28 r v) (ha (ha (ha (ha (ha (ha (ha (hm (hParam r v 8 1 0) (hOne r)) (hm (hParam r v 8 1 1) (hX r))) (hm (hParam r v 8 1 2) (hQuad r v))) (hm (hParam r v 8 1 4) (hQuart r v))) (hm (hParam r v 8 1 6) (hp6 r v))) (hm (hParam r v 8 1 7) (hp7 r v))) (hm (hParam r v 8 1 14) (hp14 r v))) (hm (hParam r v 8 1 21) (hp21 r v)))))
private theorem houtput (r:ℝ) (v:Params) : H r 56 (Tilt55.output v) (Tilt55.output (transform r v)) :=
  (ha (ha (ha (ha (ha (ha (ha (ha (ha (hm (hParam r v 9 0 0) (hOne r)) (hm (hParam r v 9 0 1) (hX r))) (hm (hParam r v 9 0 2) (hQuad r v))) (hm (hParam r v 9 0 4) (hQuart r v))) (hm (hParam r v 9 0 6) (hp6 r v))) (hm (hParam r v 9 0 7) (hp7 r v))) (hm (hParam r v 9 0 14) (hp14 r v))) (hm (hParam r v 9 0 21) (hp21 r v))) (hm (hParam r v 9 0 28) (hp28 r v))) (hm (hParam r v 9 0 56) (hp56 r v)))

/-- Actual chart55, not an abstract cone: dilation sends each source parameter
to explicit new parameters, and transforms every coefficient, including the
exceptional pivot restriction. -/
theorem coeff_transform (r:ℝ) (v:Params) (j:ℕ) :
    (Tilt55.output (transform r v)).coeff j*r^j = r^56*(Tilt55.output v).coeff j := by
  have e := congrArg (fun p:Pol=>p.coeff j) (show (Tilt55.output (transform r v)).comp (C r*X)=
      C (r^56)*Tilt55.output v from (houtput r v).eqn)
  change ((output (transform r v)).comp (C r * X)).coeff j=(C (r^56)*output v).coeff j at e
  simpa only [comp_C_mul_X_coeff,coeff_C_mul] using e
#print axioms coeff_transform
end Dilation55
end
end MF25.ChapterSix.HistoryJets
