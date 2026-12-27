import QuarterRankPhysicalFinal
import DVRMinLeading
namespace MultiplicationBudget.BReflection.QuarterRank
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {S E:Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field E] [CharZero E] [Algebra ℚ E]

def oddSlot (i:Fin 10):Fin 31 := ⟨21+i.val,by omega⟩
def extractOdd (z:Source S):Fin 10→S:=fun i=>z (oddSlot i)
def embedOdd (b:Fin 10→S):Source S:=fun i=>if h:21 ≤ i.val then b ⟨i.val-21,by omega⟩ else 0

lemma dst₂_fixed (i:Fin 16):dst₂ (fixedIndex i)%2=0 := by
  unfold dst₂ fixedIndex
  dsimp
  omega
lemma dst₂_odd (i:Fin 15):dst₂ (oddIndex i)%2=1 := by
  unfold dst₂ oddIndex
  dsimp
  omega

omit [IsDomain S] [IsDiscreteValuationRing S] [CharZero E] [Algebra ℚ E] in
lemma second_reduce_scaled (q:S→+*E) (t:S) (ht:q t=0) (x:Source S) (j:Fin 31):
    q (scaledMap₂ t x j)=H (q∘x) j := by
  unfold scaledMap₂
  rw [←Polynomial.eval_map_apply, map_family₂,ht,second_special]

/-- The actual second pencil admits integral normalized coordinates at any
finite fixed center over the sixteen independent original fixed labels. -/
theorem second_rank_dvr_division (q:S→+*E) (π t:S) (hπ:Irreducible π)
    (hqπ:q π=0) (ht:t≠0) (z y:Source S)
    (hz:∀ i:Fin 31,21 ≤ i.val→q (z i)=0)
    (hF:G₀ z=scale dst₂ t y)
    (hy:AlgebraicIndependent ℚ (fun i:Fin 16=>q (y (fixedIndex i)))) :
    ∃ x:Source S,scale src₂ t x=z := by
  classical
  obtain ⟨e,w,hw⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hπ
  let a:Source S:=fun i=>if i.val<21 then z i else 0
  let b:=extractOdd z
  have hbq:∀ j:Fin 10,q (b j)=0 := fun j=>hz (oddSlot j) (by unfold oddSlot;dsimp;omega)
  have hparts:a+embedOdd b=z := by
    funext i
    fin_cases i <;> simp [a,b,embedOdd,extractOdd,oddSlot]
  by_cases hb:b=0
  · refine ⟨a,?_⟩
    funext i
    have H:=congrFun hparts i
    rw [hb] at H
    fin_cases i <;> simp [scale,src₂,a,embedOdd,color] at H ⊢
    all_goals exact H
  obtain ⟨d,hd,u,hu,hres⟩:=leading_tuple q π hπ hqπ b hb hbq
  have hparts':scale src₂ (π^d) (a+embedOdd u)=z := by
    funext i
    have H:=congrFun hparts i
    rw [←H]
    fin_cases i <;> simp [scale,src₂,a,embedOdd,color,hu,mul_comm]
  have hde:e≤d := by
    by_contra hn
    have hlt:d<e:=by omega
    let v:=a+embedOdd u
    have hScale:scale dst₂ (π^d) (scaledMap₂ (π^d) v)=scale dst₂ t y := by
      rw [←deformation₂]
      rw [show scale src₂ (π^d) v=z from hparts']
      exact hF
    have hpqd:q (π^d)=0 := by rw [map_pow,hqπ,zero_pow (by omega : d≠0)]
    have hfix:∀ i:Fin 16,H (q∘v) (fixedIndex i)=q (y (fixedIndex i)) := by
      intro i
      have h:=congrFun hScale (fixedIndex i)
      simp only [scale,dst₂_fixed,pow_zero,mul_one] at h
      rw [←second_reduce_scaled q _ hpqd]
      exact congrArg q h
    have hodd:∀ i:Fin 15,H (q∘v) (oddIndex i)=0 := by
      intro i
      have h:=congrFun hScale (oddIndex i)
      simp only [scale,dst₂_odd,pow_one] at h
      rw [hw] at h
      have hh : scaledMap₂ (π^d) v (oddIndex i) = y (oddIndex i)*(w:S)*π^(e-d) := by
        apply mul_right_cancel₀ (pow_ne_zero d hπ.ne_zero)
        rw [h]
        calc
          y (oddIndex i)*((w:S)*π^e) = (y (oddIndex i)*(w:S))*π^(e-d+d) := by rw [Nat.sub_add_cancel (by omega)];ring
          _ = (y (oddIndex i)*(w:S)*π^(e-d))*π^d := by rw [pow_add];ring
      rw [←second_reduce_scaled q _ hpqd,hh,map_mul,map_pow,hqπ,zero_pow (by omega : e-d≠0),mul_zero]
    have hi:AlgebraicIndependent ℚ (fun i:Fin 16=>H (q∘v) (fixedIndex i)) := by
      rw [show (fun i:Fin 16=>H (q∘v) (fixedIndex i))=(fun i:Fin 16=>q (y (fixedIndex i))) from funext hfix]
      exact hy
    have hzero:=original_H_normal_rank (q∘v) hi hodd
    apply hres
    funext j
    have hh:=hzero (oddSlot j) (by unfold oddSlot;dsimp;omega)
    fin_cases j <;> simpa [v,a,embedOdd,oddSlot,Function.comp_apply] using hh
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
  fin_cases i <;> simp [scale,src₂,a,embedOdd,color,hv]

#print axioms second_rank_dvr_division
end
end MultiplicationBudget.BReflection.QuarterRank
