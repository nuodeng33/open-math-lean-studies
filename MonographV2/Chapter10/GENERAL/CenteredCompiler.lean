import CenteredRegister
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

lemma CenteredData.output_top (p:CenteredData) (m:ℕ) : (p.output m).coeff (2^m)=p.lambda := by
  unfold output
  simp only [coeff_add,coeff_C_mul,p.N_pivot,ite_true,mul_one,coeff_C]
  have hsum : (∑ i:Fin m,p.read (i.val+1)*(p.N i).coeff (2^m))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [p.N_pivot,ite_eq_right (by have := i.isLt; omega),mul_zero]
  rw [finsetSum_coeff]
  simp only [coeff_C_mul,hsum]
  simp

def CenteredData.rows (p:CenteredData) (m r i:ℕ) : ℝ :=
  if r<2*m then
    if i≤r/2+1 then decodeRow p.register (r/2+1) (p.operand (r/2) (r%2)) i else p.pad r i
  else if r=2*m then decodeRow p.register (m+1) (p.output m) i else p.pad r i

def CenteredData.compile (p:CenteredData) (m:ℕ) : RawWeights m := encode m (p.rows m)

lemma CenteredData.operand_slot (p:CenteredData) {m j b i:ℕ} (hj:j<m) (hb:b<2) (hi:i≤j+1) :
    slots m (p.compile m) (2*j+b) i=decodeRow p.register (j+1) (p.operand j b) i := by
  rw [compile,slots_encode _ _ (by omega) (by omega)]
  simp [rows,show 2*j+b<2*m by omega,show (2*j+b)/2=j by omega,show (2*j+b)%2=b by omega,hi]

lemma CenteredData.readout_slot (p:CenteredData) {m i:ℕ} (hi:i<m+2) :
    slots m (p.compile m) (2*m) i=decodeRow p.register (m+1) (p.output m) i := by
  rw [compile,slots_encode _ _ (by omega) hi]
  simp [rows]

lemma decodeRow_top (B:ℕ→Poly) (j:ℕ) (W:Poly) :
    decodeRow B (j+1) W (j+1)=W.coeff (2^j) := by simp [decodeRow]

theorem CenteredData.compile_normalized (p:CenteredData) (m:ℕ) (hLam:p.lambda≠0) :
    p.compile m ∈ fullDegree m ∧ ∀ k, actualScales m (p.compile m) k=1 := by
  apply (normalizedSource_iff m _).mpr
  refine ⟨?_,?_⟩
  · intro j hj b hb
    rw [p.operand_slot hj hb le_rfl,decodeRow_top,p.operand_top]
  · rw [p.readout_slot (by omega),decodeRow_top,p.output_top]
    exact hLam

def CenteredData.normalizedCompile (p:CenteredData) (m:ℕ) (hLam:p.lambda≠0) : NormalizedSource m :=
  ⟨p.compile m,p.compile_normalized m hLam⟩

lemma evalRegisterRow_congr {B B':ℕ→Poly} {u v:ℕ→ℝ} {n:ℕ}
    (hB:∀ i<n,B i=B' i) (hv:∀ i≤n,u i=v i) :
    evalRegisterRow B n u=evalRegisterRow B' n v := by
  unfold evalRegisterRow
  rw [hv 0 (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hB i i.isLt,hv (i.val+1) (by omega)]

theorem CenteredData.shiftedOperand_compile (p:CenteredData) {m j b:ℕ} (hLam:p.lambda≠0)
    (hj:j<m) (hb:b<2) (hreg:∀ i≤j,rawRegister (p.normalizedCompile m hLam) p.a i=p.register i) :
    shiftedLine (p.normalizedCompile m hLam) p.a j (2*j+b)=p.operand j b := by
  rw [shiftedLine_evalRegisterRow _ _ hj.le]
  calc
    _ = evalRegisterRow p.register (j+1) (decodeRow p.register (j+1) (p.operand j b)) := by
      apply evalRegisterRow_congr (fun i hi => hreg i (by omega))
      intro i hi
      exact p.operand_slot hj hb hi
    _ = p.operand j b := eval_decodeRow (fun i=>(p.register_dm i).1) (fun i=>(p.register_dm i).2) j _
      (by rw [p.register_span_eq]; exact p.operand_mem j b)

theorem CenteredData.rawRegister_compile (p:CenteredData) (m:ℕ) (hLam:p.lambda≠0)
    (j:ℕ) (hj:j≤m) : rawRegister (p.normalizedCompile m hLam) p.a j=p.register j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp [rawRegister,wire,register]
    | succ j =>
      have hjm : j<m := by omega
      have h0 := p.shiftedOperand_compile hLam hjm (by decide : 0<2) (fun i hi => ih i (by omega) (by omega))
      simp only [add_zero] at h0
      rw [rawRegister_succ_product _ _ hjm,h0,
        p.shiftedOperand_compile hLam hjm (by decide : 1<2) (fun i hi => ih i (by omega) (by omega))]
      rfl

theorem CenteredData.actual_output (p:CenteredData) (m:ℕ) (hLam:p.lambda≠0) :
    (rawPoly m (p.compile m)).comp (X+C (-p.a))=p.output m := by
  change shiftedLine (p.normalizedCompile m hLam) p.a m (2*m)=p.output m
  rw [shiftedLine_evalRegisterRow _ _ le_rfl]
  calc
    _ = evalRegisterRow p.register (m+1) (decodeRow p.register (m+1) (p.output m)) := by
      apply evalRegisterRow_congr (fun i hi => p.rawRegister_compile m hLam i (by omega))
      intro i hi
      exact p.readout_slot (by omega)
    _ = p.output m := eval_decodeRow (fun i=>(p.register_dm i).1) (fun i=>(p.register_dm i).2) m _
      (by rw [p.register_span_eq]; exact p.output_mem m)

end
end MF01.General
