import DyadicMatrix
open scoped BigOperators
namespace ChapterSixVolume
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def sevenInvPackBase:Nat:=2^31
def sevenInvPackRow (a:Fin 36→Nat):Nat:=
  ∑ i,a i*sevenInvPackBase^i.val
def sevenInvPackCol (b:Fin 36→Nat):Nat:=
  ∑ j,b j*sevenInvPackBase^(35-j.val)
def sevenInvPackMid (A B:Nat):Nat:=
  (A*B/sevenInvPackBase^35)%sevenInvPackBase

/-- Exact dot product embedded in the middle digit of one integer
product. The lower-degree contribution is below B^35 by the crude
but sufficient original bound 36²·1008² < 2³¹. Higher exponents
are multiples of B^36, so neither can alter this middle digit. -/
theorem sevenInvPackMid_exact (a b:Fin 36→Nat)
    (ha:∀ i,a i≤1008) (hb:∀ i,b i≤1008):
    sevenInvPackMid (sevenInvPackRow a) (sevenInvPackCol b)=∑ i,a i*b i:=by
  let B:=sevenInvPackBase
  have hB:0<B:=by decide
  let term:Fin 36×Fin 36→Nat:=fun p=>a p.1*b p.2*B^(p.1.val+(35-p.2.val))
  let L:Nat:=∑ p:Fin 36×Fin 36,if p.1.val<p.2.val then term p else 0
  let D:Nat:=∑ i,a i*b i
  let H:Nat:=∑ p:Fin 36×Fin 36,if p.2.val<p.1.val then
      a p.1*b p.2*B^(p.1.val+(35-p.2.val)-36) else 0
  have hm:sevenInvPackRow a*sevenInvPackCol b=∑ p,term p:=by
    unfold sevenInvPackRow sevenInvPackCol
    rw [Finset.sum_mul,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [term,B]
    rw [pow_add]
    ring
  have hd:∑ p:Fin 36×Fin 36,(if p.1=p.2 then term p else 0)=D*B^35:=by
    rw [Fintype.sum_prod_type]
    unfold D
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · have hi:i.val+(35-i.val)=35:=by have:=i.isLt;omega
      simp only [ite_true,term,hi]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hn
      exact (hn (Finset.mem_univ i)).elim
  have hh:∑ p:Fin 36×Fin 36,(if p.2.val<p.1.val then term p else 0)=B^36*H:=by
    unfold H
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h:p.2.val<p.1.val
    · rw [ite_eq_left h,ite_eq_left h]
      have he:p.1.val+(35-p.2.val)=36+(p.1.val+(35-p.2.val)-36):=by
        have:=p.1.isLt
        have:=p.2.isLt
        omega
      dsimp [term]
      nth_rw 1 [he]
      rw [pow_add]
      ring
    · simp [h]
  have hpart:(∑ p,term p)=L+D*B^35+B^36*H:=by
    rw [←hd,←hh]
    unfold L
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h:p.1.val<p.2.val
    · have hne:p.1≠p.2:=by intro he;rw [he] at h;omega
      have hn:¬p.2.val<p.1.val:=by omega
      simp [h,hne,hn]
    · by_cases h':p.2.val<p.1.val
      · have hne:p.1≠p.2:=by intro he;rw [he] at h';omega
        simp [h,h',hne]
      · have he:p.1=p.2:=Fin.ext (by omega)
        simp [he]
  have hD:D<B:=by
    have h:D≤∑ _i:Fin 36,1008*1008:=by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.mul_le_mul (ha i) (hb i)
    have h':(∑ _i:Fin 36,1008*1008)<B:=by decide
    exact h.trans_lt h'
  have hL:L<B^35:=by
    have h:L≤∑ _p:Fin 36×Fin 36,1008*1008*B^34:=by
      apply Finset.sum_le_sum
      intro p _
      by_cases he:p.1.val<p.2.val
      · rw [ite_eq_left he]
        have hp:p.1.val+(35-p.2.val)≤34:=by
          have:=p.1.isLt
          have:=p.2.isLt
          omega
        exact Nat.mul_le_mul (Nat.mul_le_mul (ha p.1) (hb p.2))
          (Nat.pow_le_pow_right hB hp)
      · simp [he]
    have hs:(∑ _p:Fin 36×Fin 36,1008*1008*B^34)=
        (36*36*1008*1008)*B^34:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      ring
    rw [hs] at h
    have hc:36*36*1008*1008<B:=by decide
    refine h.trans_lt ((Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hB)).trans_eq ?_)
    rw [show 35=1+34 by decide,pow_add,pow_one]
  unfold sevenInvPackMid
  change ((sevenInvPackRow a*sevenInvPackCol b)/B^35)%B=D
  rw [hm,hpart]
  have he:L+D*B^35+B^36*H=L+B^35*(D+B*H):=by
    rw [show 36=35+1 by decide,pow_add,pow_one]
    ring
  rw [he,Nat.add_mul_div_left _ _ (Nat.pow_pos hB),Nat.div_eq_of_lt hL,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hD]

def sevenModResidue (a:ℤ):Nat:=(a%1009).toNat

theorem sevenModResidue_le (a:ℤ):sevenModResidue a≤1008:=by
  unfold sevenModResidue
  have hn:=Int.emod_nonneg a (by decide : (1009:ℤ)≠0)
  have h:=Int.emod_lt_of_pos a (by decide : 0<(1009:ℤ))
  omega

theorem sevenModResidue_zmod (a:ℤ):((sevenModResidue a:Nat):ZMod 1009)=(a:ZMod 1009):=by
  have h:((sevenModResidue a:Nat):ℤ)=a%1009:=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by decide : (1009:ℤ)≠0))
  have h' := congrArg (fun z:ℤ=>(z:ZMod 1009)) h
  change (((sevenModResidue a:Nat):ℤ):ZMod 1009)=((a%((1009:ℕ):ℤ):ℤ):ZMod 1009) at h'
  rw [ZMod.intCast_mod _ 1009] at h'
  simpa only [Int.cast_natCast] using h'

/-- The original B0 modular inverse certification from packed exact
rows and columns, with no assumed invertibility or external authority. -/
theorem sevenDyadicMatrix_packed_det_ne_zero (B C:Matrix (Fin 36) (Fin 36) ℤ)
    (S:ℤ) (hS:S≠0) (A E:Fin 36→Nat)
    (hA:∀ i,A i=sevenInvPackRow (fun k=>sevenModResidue (B i k)))
    (hE:∀ j,E j=sevenInvPackCol (fun k=>sevenModResidue (C k j)))
    (h:∀ i j,(sevenInvPackMid (A i) (E j))%1009=if i=j then 1 else 0):
    Matrix.det (((S:ℝ)⁻¹) • B.map (fun x:ℤ=>(x:ℝ)))≠0:=by
  let X:=B.map (fun x:ℤ=>(x:ZMod 1009))
  let Y:=C.map (fun x:ℤ=>(x:ZMod 1009))
  have hXY:X*Y=1:=by
    ext i j
    have hh:=h i j
    rw [hA i,hE j,sevenInvPackMid_exact _ _ (fun k=>sevenModResidue_le _) (fun k=>sevenModResidue_le _)] at hh
    have hz:=congrArg (fun z:Nat=>(z:ZMod 1009)) hh
    rw [ZMod.natCast_mod] at hz
    simp only [Nat.cast_sum,Nat.cast_mul,sevenModResidue_zmod] at hz
    change (∑ k,(B i k:ZMod 1009)*(C k j:ZMod 1009))=(1:Matrix (Fin 36) (Fin 36) (ZMod 1009)) i j
    by_cases he:i=j
    · rw [ite_eq_left he,Nat.cast_one] at hz
      simpa only [Matrix.one_apply,ite_eq_left he] using hz
    · rw [ite_eq_right he,Nat.cast_zero] at hz
      simpa only [Matrix.one_apply,ite_eq_right he] using hz
  have hX:X.det≠0:=by
    intro h
    have hd:X.det*Y.det=1:=by rw [←Matrix.det_mul,hXY,Matrix.det_one]
    rw [h,zero_mul] at hd
    exact (by decide +kernel : (0:ZMod 1009)≠1) hd
  have hB:B.det≠0:=by
    intro h
    apply hX
    change (B.map (fun x:ℤ=>(x:ZMod 1009))).det=0
    rw [←Int.cast_det,h,Int.cast_zero]
  rw [Matrix.det_smul,←Int.cast_det]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hS))) (by exact_mod_cast hB)

#print axioms sevenInvPackMid_exact
#print axioms sevenDyadicMatrix_packed_det_ne_zero
end ChapterSixVolume
