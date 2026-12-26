import ActualCanonicalRows
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def canonicalReduce (B:ℕ→Poly) (j:ℕ) (W:Poly) : Poly := W - canonicalExpand B j W

theorem canonicalReduce_add (B:ℕ→Poly) (j:ℕ) (W V:Poly) :
    canonicalReduce B j (W+V)=canonicalReduce B j W+canonicalReduce B j V := by
  unfold canonicalReduce
  rw [canonicalExpand_add]
  abel

theorem canonicalReduce_span (B:ℕ→Poly) (hd:∀ j,(B j).natDegree=2^j)
    (hm:∀j,(B j).Monic) (j:ℕ) (W:Poly) (hw:W∈registerSpan B j) :
    canonicalReduce B j W=0 := by
  unfold canonicalReduce
  rw [canonicalExpand_eq B hd hm j W hw,sub_self]

def centeredOperand {m:ℕ} (z:NormalizedSource m) (a:ℝ) (j b:ℕ) : Poly :=
  shiftedLine z a j (2*j+b) - C ((shiftedLine z a j (2*j+b)).coeff 0)

def extractedU {m:ℕ} (z:NormalizedSource m) (a:ℝ) (j:ℕ) : Poly :=
  C (1/2 : ℝ)*(centeredOperand z a j 0+centeredOperand z a j 1)-actualCanonical z a j

def extractedD {m:ℕ} (z:NormalizedSource m) (a:ℝ) (j:ℕ) : Poly :=
  C (1/2 : ℝ)*(centeredOperand z a j 0-centeredOperand z a j 1)

lemma centeredOperand_expand {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j b:ℕ}
    (hj:j<m) (hb:b<2) :
    centeredOperand z a j b = actualCanonical z a j+
      ∑ i:Fin j,C ((shiftedLine z a j (2*j+b)).coeff (2^i.val))*actualCanonical z a i := by
  unfold centeredOperand
  conv_lhs => lhs; rw [shiftedOperand_expand z a hj hb]
  abel

lemma halfC_two : (C (1/2:ℝ):Poly)*2=1 := by
  change C (1/2:ℝ)*C 2=1
  rw [←map_mul]
  norm_num

lemma halfC_add (x y:ℝ) :
    C ((x+y)/2) = (C (1/2:ℝ):Poly)*(C x+C y) := by
  rw [←map_add,←map_mul]
  congr 1
  ring

lemma halfC_sub (x y:ℝ) :
    C ((x-y)/2) = (C (1/2:ℝ):Poly)*(C x-C y) := by
  rw [←map_sub,←map_mul]
  congr 1
  ring

theorem extractedU_expand {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:j<m) :
    extractedU z a j =
      ∑ i:Fin j, C (((shiftedLine z a j (2*j)).coeff (2^i.val)+
        (shiftedLine z a j (2*j+1)).coeff (2^i.val))/2)*actualCanonical z a i := by
  unfold extractedU
  rw [centeredOperand_expand z a hj (by decide : 0<2),centeredOperand_expand z a hj (by decide : 1<2)]
  simp only [add_zero]
  let A := actualCanonical z a j
  let M := ∑ i:Fin j, C ((shiftedLine z a j (2*j)).coeff (2^i.val))*actualCanonical z a i
  let N := ∑ i:Fin j, C ((shiftedLine z a j (2*j+1)).coeff (2^i.val))*actualCanonical z a i
  change C (1/2:ℝ)*(A+M+(A+N))-A=_
  rw [show C (1/2:ℝ)*(A+M+(A+N))-A=C (1/2:ℝ)*2*A - A+C (1/2:ℝ)*(M+N) by ring,
    halfC_two,one_mul,sub_self,zero_add]
  unfold M N
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [halfC_add]
  ring

theorem extractedD_expand {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:j<m) :
    extractedD z a j =
      ∑ i:Fin j, C (((shiftedLine z a j (2*j)).coeff (2^i.val)-
        (shiftedLine z a j (2*j+1)).coeff (2^i.val))/2)*actualCanonical z a i := by
  unfold extractedD
  rw [centeredOperand_expand z a hj (by decide : 0<2),centeredOperand_expand z a hj (by decide : 1<2)]
  simp only [add_zero,add_sub_add_left_eq_sub]
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [halfC_sub]
  ring

lemma rawRegister_succ_product {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:j<m) :
    rawRegister z a (j+1) = shiftedLine z a j (2*j)*shiftedLine z a j (2*j+1) := by
  simp [rawRegister,show j+1≤m by omega,wire,shiftedLine,mul_comp]

theorem actualCanonical_succ (m:ℕ) (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:j<m) :
    actualCanonical z a (j+1) =
      canonicalReduce (rawRegister z a) j ((actualCanonical z a j+extractedU z a j)^2-(extractedD z a j)^2) := by
  let P := shiftedLine z a j (2*j)
  let Q := shiftedLine z a j (2*j+1)
  let c := P.coeff 0
  let d := Q.coeff 0
  let A := actualCanonical z a j
  let U := extractedU z a j
  let D := extractedD z a j
  let W := (A+U)^2-D^2
  let V := C c*Q+C d*P-C (c*d)
  have he : P*Q=W+V := by
    have h4 : (C (1/2:ℝ):Poly)*C (1/2:ℝ)*4=1 := by
      rw [show (C (1/2:ℝ):Poly)*C (1/2:ℝ)*4=(C (1/2:ℝ)*2)*(C (1/2:ℝ)*2) by ring,halfC_two,mul_one]
    have hu : A+U = C (1/2:ℝ)*((P-C c)+(Q-C d)) := by
      unfold A U extractedU centeredOperand P Q c d
      simp [P,Q]
    have hd : D = C (1/2:ℝ)*((P-C c)-(Q-C d)) := by
      unfold D extractedD centeredOperand P Q c d
      simp [P,Q]
    unfold W V
    rw [hu,hd,show (C (1/2:ℝ)*((P-C c)+(Q-C d)))^2-
      (C (1/2:ℝ)*((P-C c)-(Q-C d)))^2 =
      C (1/2:ℝ)*C (1/2:ℝ)*4*((P-C c)*(Q-C d)) by ring,h4,one_mul,map_mul]
    ring
  have hV : V∈registerSpan (rawRegister z a) j := by
    unfold V
    apply Submodule.sub_mem _ (Submodule.add_mem _ _ _) (registerSpan_C _ _ _)
    · rw [←smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (shiftedLine_span z a hj.le _)
    · rw [←smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (shiftedLine_span z a hj.le _)
  have h0 : canonicalReduce (rawRegister z a) j V=0 :=
    canonicalReduce_span _ (fun i => (rawRegister_degree_monic z a i).1)
      (fun i => (rawRegister_degree_monic z a i).2) _ _ hV
  unfold actualCanonical
  rw [canonicalizeRegisters]
  change rawRegister z a (j+1)-C ((rawRegister z a (j+1)).coeff 0)-
    ∑ i:Fin (j+1),C ((rawRegister z a (j+1)).coeff (2^i.val))*canonicalizeRegisters (rawRegister z a) i = _
  rw [rawRegister_succ_product z a hj]
  change P*Q-C ((P*Q).coeff 0) - ∑ i:Fin (j+1),C ((P*Q).coeff (2^i.val))*canonicalizeRegisters (rawRegister z a) i =
    canonicalReduce (rawRegister z a) j W
  rw [show P*Q-C ((P*Q).coeff 0)-_ = canonicalReduce (rawRegister z a) j (P*Q) by unfold canonicalReduce canonicalExpand; abel]
  rw [he,canonicalReduce_add,h0,add_zero]

end
end MF01.General
