import MaskedSoundCore
import DyadicJetOps
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def maskedMulNumerator (M:Finset (ι×ι)) (D E:DyadicJet ι κ) (r t:ℤ):ℤ:=
  2*D.c.absUpper*t+2*E.c.absUpper*r+2*D.normA*E.normA
    -(∑ p∈M,(D.a p.1).absUpper*(E.a p.2).absUpper)
    -(∑ p∈M,(D.a p.2).absUpper*(E.a p.1).absUpper)

def maskedMulRest (M:Finset (ι×ι)) (D E:DyadicJet ι κ) (r t S:ℤ):ℤ:=
  ceilDivInt (maskedMulNumerator M D E r t) (2*S)

theorem masked_abs_upper {S:ℤ} (hS:0<S) {I:DyadicIvl} {x:ℝ} (hx:I.Holds S x):
    |x|≤(I.absUpper:ℝ)/S:=by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  exact (le_div_iff₀ hs).mpr (by simpa [mul_comm] using DyadicIvl.absUpper_boundScaled hS hx)

omit [Fintype κ] in
theorem masked_mul_rest_bound {M:Finset (ι×ι)} {D E:DyadicJet ι κ}
    {r t S:ℤ} {x y:TaylorModel ι κ} (hS:0<S)
    (hx:MaskedSound M D r S x) (hy:MaskedSound M E t S y) (B0:ℝ) (f:κ):
    (S:ℝ)*maskedRest M (x.mulAt y B0 f).H≤(maskedMulRest M D E r t S:ℝ):=by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  let A:ι→ℝ:=fun i=>(D.a i).absUpper/S
  let B:ι→ℝ:=fun i=>(E.a i).absUpper/S
  have hA:∀ i,|x.a i|≤A i:=fun i=>masked_abs_upper hS (hx.2.1 i)
  have hB:∀ i,|y.a i|≤B i:=fun i=>masked_abs_upper hS (hy.2.1 i)
  have hr:maskedRest M x.H≤(r:ℝ)/S:=(le_div_iff₀ hs).mpr (by simpa [mul_comm] using hx.2.2.2.1)
  have ht:maskedRest M y.H≤(t:ℝ)/S:=(le_div_iff₀ hs).mpr (by simpa [mul_comm] using hy.2.2.2.1)
  have h:=maskedRest_mulAt M x y B0 f A B ((D.c.absUpper:ℝ)/S) ((E.c.absUpper:ℝ)/S)
    ((r:ℝ)/S) ((t:ℝ)/S) hA hB (masked_abs_upper hS hx.1) (masked_abs_upper hS hy.1) hr ht
  have ha:(∑ i,A i)=(D.normA:ℝ)/S:=by
    simp only [A,←Finset.sum_div,DyadicJet.normA,Int.cast_sum]
  have hb:(∑ i,B i)=(E.normA:ℝ)/S:=by
    simp only [B,←Finset.sum_div,DyadicJet.normA,Int.cast_sum]
  have hab:(∑ p∈M,A p.1*B p.2)=
      ((∑ p∈M,(D.a p.1).absUpper*(E.a p.2).absUpper:ℤ):ℝ)/S^2:=by
    simp only [A,B,div_mul_div_comm,←Finset.sum_div,Int.cast_sum,Int.cast_mul,pow_two]
  have hba:(∑ p∈M,A p.2*B p.1)=
      ((∑ p∈M,(D.a p.2).absUpper*(E.a p.1).absUpper:ℤ):ℝ)/S^2:=by
    simp only [A,B,div_mul_div_comm,←Finset.sum_div,Int.cast_sum,Int.cast_mul,pow_two]
  rw [ha,hb,hab,hba] at h
  have hs2:0<2*S:=by omega
  have hs2r:0<(2:ℝ)*S:=by positivity
  have hc:=ediv_ceil_bound (maskedMulNumerator M D E r t) (2*S) hs2
  calc
    _≤(S:ℝ)*_:=mul_le_mul_of_nonneg_left h hs.le
    _=(maskedMulNumerator M D E r t:ℝ)/(2*S):=by
      unfold maskedMulNumerator
      push_cast
      (field_simp [hs.ne']; ring)
    _≤_:=by
      unfold maskedMulRest
      exact (div_le_iff₀ hs2r).mpr (by simpa [Int.cast_mul,mul_comm] using hc)

omit [Fintype κ] [DecidableEq κ] in
theorem masked_add_sound {M:Finset (ι×ι)} {D E:DyadicJet ι κ}
    {r t S:ℤ} {x y:TaylorModel ι κ} (hS:0<S)
    (hx:MaskedSound M D r S x) (hy:MaskedSound M E t S y):
    MaskedSound M (D.add E) (r+t) S (x.add y):=by
  refine ⟨DyadicIvl.add_holds hx.1 hy.1,fun i=>DyadicIvl.add_holds (hx.2.1 i) (hy.2.1 i),
    fun p hp=>DyadicIvl.add_holds (hx.2.2.1 p hp) (hy.2.2.1 p hp),?_,
    fun k=>DyadicIvl.add_holds (hx.2.2.2.2 k) (hy.2.2.2.2 k)⟩
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have h:=mul_le_mul_of_nonneg_left (maskedRest_add M x y) hs.le
  rw [mul_add] at h
  push_cast
  linarith [hx.2.2.2.1,hy.2.2.2.1]

def maskedScaleRest (C:DyadicIvl) (r S:ℤ):ℤ:=ceilDivInt (C.absUpper*r) S

omit [Fintype κ] [DecidableEq κ] in
theorem masked_scale_sound {M:Finset (ι×ι)} {D:DyadicJet ι κ}
    {r S:ℤ} {x:TaylorModel ι κ} {C:DyadicIvl} {c:ℝ} (hS:0<S)
    (hc:C.Holds S c) (hx:MaskedSound M D r S x):
    MaskedSound M (D.scale S C) (maskedScaleRest C r S) S (x.smul c):=by
  refine ⟨DyadicIvl.mul_holds hS hc hx.1,fun i=>DyadicIvl.mul_holds hS hc (hx.2.1 i),
    fun p hp=>DyadicIvl.mul_holds hS hc (hx.2.2.1 p hp),?_,
    fun k=>DyadicIvl.mul_holds hS hc (hx.2.2.2.2 k)⟩
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hh:=maskedRest_nonneg M x.H
  rw [maskedRest_scale]
  calc
    _ = |c| * ((S:ℝ)*maskedRest M x.H):=by ring
    _≤((C.absUpper:ℝ)/S)*(r:ℝ):=
      mul_le_mul (masked_abs_upper hS hc) hx.2.2.2.1 (mul_nonneg hs.le hh)
        ((abs_nonneg c).trans (masked_abs_upper hS hc))
    _=((C.absUpper*r:ℤ):ℝ)/S:=by push_cast;ring
    _≤_:=by
      unfold maskedScaleRest
      exact (div_le_iff₀ hs).mpr (by simpa [mul_comm] using ediv_ceil_bound (C.absUpper*r) S hS)

/-- The same signed jet multiplication on each selected component,
with the fresh signed-tail coefficient computed from the masked norm. -/
def maskedMulJet (M:Finset (ι×ι)) (D E:DyadicJet ι κ) (r t S:ℤ) (f:κ):DyadicJet ι κ:=
  let m:=DyadicIvl.mul S
  let b:=maskedFreshBound M D E r t S
  ⟨m D.c E.c,fun i=>(m D.c (E.a i)).add (m E.c (D.a i)),
    fun i j=>((m D.c (E.H i j)).add (m E.c (D.H i j))).add
      (m ((m (D.a i) (E.a j)).add (m (D.a j) (E.a i))) (DyadicIvl.ofFrac S 1 2)),
    fun k=>if k=f then ⟨b,b⟩ else (m D.c (E.k k)).add (m E.c (D.k k))⟩

theorem masked_mul_sound {M:Finset (ι×ι)} {D E:DyadicJet ι κ}
    {r t S:ℤ} {x y:TaylorModel ι κ} (hS:0<S)
    (hx:MaskedSound M D r S x) (hy:MaskedSound M E t S y)
    (f:κ) (hxf:x.k f=0) (hyf:y.k f=0):
    MaskedSound M (maskedMulJet M D E r t S f) (maskedMulRest M D E r t S) S
      (x.mulAt y ((maskedFreshBound M D E r t S:ℝ)/S) f):=by
  have hh:(DyadicIvl.ofFrac S 1 2).Holds S (1/2:ℝ):=by
    simpa using (DyadicIvl.ofFrac_holds (S:=S) (a:=1) (b:=2) (by norm_num))
  refine ⟨DyadicIvl.mul_holds hS hx.1 hy.1,
    fun i=>DyadicIvl.add_holds (DyadicIvl.mul_holds hS hx.1 (hy.2.1 i))
      (DyadicIvl.mul_holds hS hy.1 (hx.2.1 i)),?_,
    masked_mul_rest_bound hS hx hy _ f,?_⟩
  · intro p hp
    have ha:=DyadicIvl.add_holds (DyadicIvl.mul_holds hS hx.1 (hy.2.2.1 p hp))
      (DyadicIvl.mul_holds hS hy.1 (hx.2.2.1 p hp))
    have hb:=DyadicIvl.mul_holds hS (DyadicIvl.add_holds
      (DyadicIvl.mul_holds hS (hx.2.1 p.1) (hy.2.1 p.2))
      (DyadicIvl.mul_holds hS (hx.2.1 p.2) (hy.2.1 p.1))) hh
    simpa [maskedMulJet,TaylorModel.mulAt,div_eq_mul_inv] using DyadicIvl.add_holds ha hb
  · intro k
    by_cases hk:k=f
    · subst k
      have hs:(S:ℝ)≠0:=by exact_mod_cast hS.ne'
      simp [maskedMulJet,TaylorModel.mulAt,hxf,hyf,DyadicIvl.Holds,mul_div_cancel₀ _ hs]
    · simpa [maskedMulJet,TaylorModel.mulAt,hk] using DyadicIvl.add_holds
        (DyadicIvl.mul_holds hS hx.1 (hy.2.2.2.2 k))
        (DyadicIvl.mul_holds hS hy.1 (hx.2.2.2.2 k))

#print axioms masked_mul_rest_bound
#print axioms masked_add_sound
#print axioms masked_scale_sound
#print axioms masked_mul_sound
end
end ChapterSixVolume
