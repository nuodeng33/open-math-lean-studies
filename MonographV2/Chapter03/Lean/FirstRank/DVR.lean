import FirstRank.Core
import DVRMinLeading
namespace MultiplicationBudget.BReflection.FirstRank
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {S E:Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field E] [CharZero E]

def oddSlot (i:Fin 10):Fin 31 := ⟨if i.val < 8 then i.val+13 else i.val+21,by split <;> omega⟩
def extractOdd (z:AffineB.Labels S):Fin 10→S:=fun i=>z (oddSlot i)
def embedOdd (b:Fin 10→S):AffineB.Labels S:=fun i=>if h:OddSlot i then b ⟨if i.val < 21 then i.val-13 else i.val-21,by unfold OddSlot at h;split <;> omega⟩ else 0

lemma dst₁_fixed (i:Fin 16):dst₁ (evenIndex i)%2=0 := by
  unfold dst₁ evenIndex
  dsimp
  omega
lemma dst₁_odd (i:Fin 15):dst₁ (oddIndex i)%2=1 := by
  unfold dst₁ oddIndex
  dsimp
  omega

omit [IsDomain S] [IsDiscreteValuationRing S] [CharZero E] in
lemma first_reduce_scaled (q:S→+*E) (t:S) (ht:q t=0) (x:AffineB.Labels S) (j:Fin 31):
    q (scaledMap₁ t x j)=G₀ (q∘x) j := by
  unfold scaledMap₁
  rw [←Polynomial.eval_map_apply, map_family₁,ht,first_special]

/-- The actual first pencil admits integral normalized coordinates at any
finite fixed center over the sixteen independent original fixed labels. -/
theorem first_rank_dvr_division (q:S→+*E) (π t:S) (hπ:Irreducible π)
    (hqπ:q π=0) (ht:t≠0) (z y:AffineB.Labels S)
    (hz:∀ i:Fin 31,OddSlot i→q (z i)=0)
    (hF:OrderedB.values (AffineB.F z)=scale dst₁ t y)
    (hy:AlgebraicIndependent ℚ (fun i:Fin 16=>q (y (evenIndex i)))) :
    ∃ x:AffineB.Labels S,scale src₁ t x=z := by
  classical
  obtain ⟨e,w,hw⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hπ
  let a:AffineB.Labels S:=fun i=>if OddSlot i then 0 else z i
  let b:=extractOdd z
  have hbq:∀ j:Fin 10,q (b j)=0 := fun j=>hz (oddSlot j) (by fin_cases j <;> decide)
  have hparts:a+embedOdd b=z := by
    funext i
    fin_cases i <;> simp [a,b,embedOdd,extractOdd,oddSlot,OddSlot]
  by_cases hb:b=0
  · refine ⟨a,?_⟩
    funext i
    have H:=congrFun hparts i
    rw [hb] at H
    fin_cases i <;> simp [scale,src₁,a,embedOdd,OddSlot,color] at H ⊢
    all_goals exact H
  obtain ⟨d,hd,u,hu,hres⟩:=leading_tuple q π hπ hqπ b hb hbq
  have hparts':scale src₁ (π^d) (a+embedOdd u)=z := by
    funext i
    have H:=congrFun hparts i
    rw [←H]
    fin_cases i <;> simp [scale,src₁,a,embedOdd,OddSlot,color,hu,mul_comm]
  have hde:e≤d := by
    by_contra hn
    have hlt:d<e:=by omega
    let v:=a+embedOdd u
    have hScale:scale dst₁ (π^d) (scaledMap₁ (π^d) v)=scale dst₁ t y := by
      rw [←deformation₁]
      rw [show scale src₁ (π^d) v=z from hparts']
      exact hF
    have hpqd:q (π^d)=0 := by rw [map_pow,hqπ,zero_pow (by omega : d≠0)]
    have hfix:∀ i:Fin 16,G₀ (q∘v) (evenIndex i)=q (y (evenIndex i)) := by
      intro i
      have h:=congrFun hScale (evenIndex i)
      simp only [scale,dst₁_fixed,pow_zero,mul_one] at h
      rw [←first_reduce_scaled q _ hpqd]
      exact congrArg q h
    have hodd:∀ i:Fin 15,G₀ (q∘v) (oddIndex i)=0 := by
      intro i
      have h:=congrFun hScale (oddIndex i)
      simp only [scale,dst₁_odd,pow_one] at h
      rw [hw] at h
      have hh : scaledMap₁ (π^d) v (oddIndex i) = y (oddIndex i)*(w:S)*π^(e-d) := by
        apply mul_right_cancel₀ (pow_ne_zero d hπ.ne_zero)
        rw [h]
        calc
          y (oddIndex i)*((w:S)*π^e) = (y (oddIndex i)*(w:S))*π^(e-d+d) := by rw [Nat.sub_add_cancel (by omega)];ring
          _ = (y (oddIndex i)*(w:S)*π^(e-d))*π^d := by rw [pow_add];ring
      rw [←first_reduce_scaled q _ hpqd,hh,map_mul,map_pow,hqπ,zero_pow (by omega : e-d≠0),mul_zero]
    have hi:AlgebraicIndependent ℚ (fun i:Fin 16=>G₀ (q∘v) (evenIndex i)) := by
      rw [show (fun i:Fin 16=>G₀ (q∘v) (evenIndex i))=(fun i:Fin 16=>q (y (evenIndex i))) from funext hfix]
      exact hy
    have hzero:=original_G_normal_rank (q∘v) hi hodd
    apply hres
    funext j
    have hh:=hzero (oddSlot j) (by fin_cases j <;> decide)
    fin_cases j <;> simpa [v,a,embedOdd,oddSlot,OddSlot,Function.comp_apply] using hh
  let v:Fin 10→S:=fun j=>u j*π^(d-e)*((w⁻¹:Sˣ):S)
  have hv:∀ j,b j=v j*t := by
    intro j
    change b j=(u j*π^(d-e)*((w⁻¹:Sˣ):S))*t
    rw [hu j,hw]
    calc
      π^d*u j = π^(e+(d-e))*u j := by rw [Nat.add_sub_of_le hde]
      _ = (u j*π^(d-e)*((w⁻¹:Sˣ):S))*((w:S)*π^e) := by
        rw [pow_add]
        calc
          _ = (u j*π^(d-e)*π^e)*(((w⁻¹:Sˣ):S)*(w:S)) := by simp;ring
          _ = _ := by ring
  refine ⟨a+embedOdd v,?_⟩
  funext i
  have H:=congrFun hparts i
  rw [←H]
  fin_cases i <;> simp [scale,src₁,a,embedOdd,OddSlot,color,hv]

#print axioms first_rank_dvr_division
end
end MultiplicationBudget.BReflection.FirstRank
