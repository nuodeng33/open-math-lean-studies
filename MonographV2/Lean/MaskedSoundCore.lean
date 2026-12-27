import MaskedRestTheory
import DyadicJetBounds
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The ordinary interval jet retains c,a,k and the exact selected
H entries; all unselected H fields are ignored. The separate integer
rest majorizes the sum of absolute actual omitted coefficients. -/
def MaskedSound (M:Finset (ι×ι)) (D:DyadicJet ι κ) (rest S:ℤ) (x:TaylorModel ι κ):Prop:=
  D.c.Holds S x.c ∧ (∀ i,(D.a i).Holds S (x.a i)) ∧
  (∀ p∈M,(D.H p.1 p.2).Holds S (x.H p.1 p.2)) ∧
  (S:ℝ)*maskedRest M x.H≤(rest:ℝ) ∧
  (∀ k,(D.k k).Holds S (x.k k))

def maskedOtherNorm (M:Finset (ι×ι)) (D:DyadicJet ι κ) (rest:ℤ):ℤ:=
  (∑ p∈M,(D.H p.1 p.2).absUpper)+rest+∑ k,(D.k k).absUpper

def maskedTotalBound (M:Finset (ι×ι)) (D:DyadicJet ι κ) (rest:ℤ):ℤ:=
  D.c.absUpper+D.normA+maskedOtherNorm M D rest

omit [Fintype κ] in
theorem masked_normA_sound {M:Finset (ι×ι)} {D:DyadicJet ι κ} {rest S:ℤ} {x:TaylorModel ι κ}
    (hS:0<S) (h:MaskedSound M D rest S x):
    x.linearNorm≤(D.normA:ℝ)/S:=by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  apply (le_div_iff₀ hs).mpr
  unfold TaylorModel.linearNorm DyadicJet.normA
  rw [mul_comm,Finset.mul_sum]
  push_cast
  exact Finset.sum_le_sum fun i _=>DyadicIvl.absUpper_boundScaled hS (h.2.1 i)

theorem masked_otherNorm_sound {M:Finset (ι×ι)} {D:DyadicJet ι κ} {rest S:ℤ} {x:TaylorModel ι κ}
    (hS:0<S) (h:MaskedSound M D rest S x):
    x.otherNorm≤(maskedOtherNorm M D rest:ℝ)/S:=by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hsel:(S:ℝ)*(∑ p∈M,|x.H p.1 p.2|)≤(∑ p∈M,((D.H p.1 p.2).absUpper:ℝ)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp=>DyadicIvl.absUpper_boundScaled hS (h.2.2.1 p hp)
  have htail:(S:ℝ)*(∑ k,|x.k k|)≤(∑ k,((D.k k).absUpper:ℝ)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _=>DyadicIvl.absUpper_boundScaled hS (h.2.2.2.2 k)
  have hpart:maskedRest M x.H+(∑ p∈M,|x.H p.1 p.2|)=∑ i,∑ j,|x.H i j|:=by
    unfold maskedRest
    rw [Finset.sum_sdiff (Finset.subset_univ M),Fintype.sum_prod_type]
  apply (le_div_iff₀ hs).mpr
  unfold TaylorModel.otherNorm maskedOtherNorm
  push_cast
  rw [←hpart,mul_comm,mul_add,mul_add]
  linarith [h.2.2.2.1,hsel,htail]

theorem masked_eval_bound {M:Finset (ι×ι)} {D:DyadicJet ι κ} {rest S:ℤ} {x:TaylorModel ι κ}
    (hS:0<S) (h:MaskedSound M D rest S x) (v:ι→ℝ) (u:κ→ℝ)
    (hv:∀i,|v i|≤1) (hu:∀k,|u k|≤1):
    |x.eval v u|≤(maskedTotalBound M D rest:ℝ)/S:=by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hc:|x.c|≤(D.c.absUpper:ℝ)/S:=(le_div_iff₀ hs).mpr
    (by simpa [mul_comm] using DyadicIvl.absUpper_boundScaled hS h.1)
  have hn:=masked_normA_sound hS h
  have ho:=masked_otherNorm_sound hS h
  refine (x.abs_eval v u hv hu).trans ?_
  unfold maskedTotalBound
  push_cast
  rw [add_div,add_div]
  exact add_le_add (add_le_add hc hn) ho

def maskedFreshBound (M:Finset (ι×ι)) (D E:DyadicJet ι κ) (r t S:ℤ):ℤ:=
  ceilDivInt (D.normA*maskedOtherNorm M E t+E.normA*maskedOtherNorm M D r+
    maskedOtherNorm M D r*maskedOtherNorm M E t) S

theorem maskedFreshBound_sound {M:Finset (ι×ι)} {D E:DyadicJet ι κ}
    {r t S:ℤ} {x y:TaylorModel ι κ} (hS:0<S)
    (hx:MaskedSound M D r S x) (hy:MaskedSound M E t S y):
    x.linearNorm*y.otherNorm+y.linearNorm*x.otherNorm+x.otherNorm*y.otherNorm
      ≤ (maskedFreshBound M D E r t S:ℝ)/S:=by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have ax:=masked_normA_sound hS hx
  have ay:=masked_normA_sound hS hy
  have bx:=masked_otherNorm_sound hS hx
  have by_:=masked_otherNorm_sound hS hy
  have xA:0≤x.linearNorm:=by unfold TaylorModel.linearNorm; positivity
  have yA:0≤y.linearNorm:=by unfold TaylorModel.linearNorm; positivity
  have xB:0≤x.otherNorm:=by unfold TaylorModel.otherNorm; positivity
  have yB:0≤y.otherNorm:=by unfold TaylorModel.otherNorm; positivity
  let n:=D.normA*maskedOtherNorm M E t+E.normA*maskedOtherNorm M D r+
    maskedOtherNorm M D r*maskedOtherNorm M E t
  calc
    _ ≤ ((D.normA:ℝ)/S)*((maskedOtherNorm M E t:ℝ)/S)+
        ((E.normA:ℝ)/S)*((maskedOtherNorm M D r:ℝ)/S)+
        ((maskedOtherNorm M D r:ℝ)/S)*((maskedOtherNorm M E t:ℝ)/S):=by
      exact add_le_add (add_le_add (mul_le_mul ax by_ yB (xA.trans ax))
        (mul_le_mul ay bx xB (yA.trans ay))) (mul_le_mul bx by_ yB (xB.trans bx))
    _=(n:ℝ)/S/S:=by dsimp [n];push_cast;ring
    _≤_:=by
      apply div_le_div_of_nonneg_right _ hs.le
      exact (div_le_iff₀ hs).mpr (ediv_ceil_bound n S hS)

#print axioms masked_otherNorm_sound
#print axioms masked_eval_bound
#print axioms maskedFreshBound_sound
end
end ChapterSixVolume
