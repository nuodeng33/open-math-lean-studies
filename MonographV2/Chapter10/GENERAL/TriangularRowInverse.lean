import CenterQuartic
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

/-- Decode a polynomial in the constant and first n monic dyadic-degree
registers by eliminating their pivots from highest to lowest. No division. -/
def decodeRow (B:ℕ→Poly) : ℕ→Poly→ℕ→ℝ
  | 0,W,i => if i=0 then W.coeff 0 else 0
  | n+1,W,i =>
    let c := W.coeff (2^n)
    if i=n+1 then c else decodeRow B n (W-C c*B n) i

def evalRegisterRow (B:ℕ→Poly) (n:ℕ) (v:ℕ→ℝ) : Poly :=
  C (v 0)+∑ i:Fin n,C (v (i.val+1))*B i

lemma evalRegisterRow_succ (B:ℕ→Poly) (n:ℕ) (v:ℕ→ℝ) :
    evalRegisterRow B (n+1) v = evalRegisterRow B n v+C (v (n+1))*B n := by
  unfold evalRegisterRow
  rw [Fin.sum_univ_castSucc]
  simp
  abel

lemma evalRegisterRow_degree {B:ℕ→Poly} (hd:∀j,(B j).natDegree=2^j) (n:ℕ) (v:ℕ→ℝ) :
    (evalRegisterRow B (n+1) v).natDegree≤2^n := by
  unfold evalRegisterRow
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · apply weighted_degree
    intro i
    rw [hd]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma evalRegisterRow_top {B:ℕ→Poly} (hd:∀j,(B j).natDegree=2^j)
    (hm:∀j,(B j).Monic) (n:ℕ) (v:ℕ→ℝ) :
    (evalRegisterRow B (n+1) v).coeff (2^n)=v (n+1) := by
  rw [evalRegisterRow_succ,coeff_add,coeff_C_mul,←hd n,(hm n).coeff_natDegree,mul_one,hd n]
  have hz : (evalRegisterRow B n v).coeff (2^n)=0 := by
    cases n with
    | zero => simp [evalRegisterRow,coeff_C]
    | succ n =>
      apply coeff_eq_zero_of_natDegree_lt
      exact (evalRegisterRow_degree hd n v).trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega))
  rw [hz,zero_add]

theorem decodeRow_eval {B:ℕ→Poly} (hd:∀j,(B j).natDegree=2^j)
    (hm:∀j,(B j).Monic) (n:ℕ) (v:ℕ→ℝ) (i:ℕ) (hi:i≤n) :
    decodeRow B n (evalRegisterRow B n v) i=v i := by
  induction n with
  | zero =>
    have he:i=0 := by omega
    subst i
    simp [decodeRow,evalRegisterRow]
  | succ n ih =>
    rw [decodeRow,evalRegisterRow_top hd hm n]
    split
    · rename_i h; rw [h]
    · dsimp only
      rw [evalRegisterRow_succ,add_sub_cancel_right]
      exact ih (by omega)

lemma evalRegisterRow_add (B:ℕ→Poly) (n:ℕ) (u v:ℕ→ℝ) :
    evalRegisterRow B n (fun i=>u i+v i)=evalRegisterRow B n u+evalRegisterRow B n v := by
  simp only [evalRegisterRow,map_add,add_mul,Finset.sum_add_distrib]
  abel

lemma evalRegisterRow_smul (B:ℕ→Poly) (n:ℕ) (r:ℝ) (u:ℕ→ℝ) :
    evalRegisterRow B n (fun i=>r*u i)=r • evalRegisterRow B n u := by
  simp only [evalRegisterRow,smul_eq_C_mul,map_mul,mul_assoc,mul_add,Finset.mul_sum]

theorem registerSpan_has_row (B:ℕ→Poly) (j:ℕ) (W:Poly)
    (hw:W∈registerSpan B j) : ∃ v:ℕ→ℝ, evalRegisterRow B (j+1) v=W := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases mem_insert_iff.mp hx with rfl|⟨i,hi,rfl⟩
    · refine ⟨fun k=>if k=0 then 1 else 0,?_⟩
      simp [evalRegisterRow]
    · refine ⟨fun k=>if k=i+1 then 1 else 0,?_⟩
      unfold evalRegisterRow
      simp only [show 0≠i+1 by omega,ite_false,map_zero,zero_add]
      let q : Fin (j+1) := ⟨i,Nat.lt_succ_of_le hi⟩
      rw [Finset.sum_eq_single q]
      · simp [q]
      · intro k _ hk
        have hn : k.val≠i := fun h => hk (Fin.ext h)
        simp [hn]
      · simp
  | zero => exact ⟨fun _=>0,by simp [evalRegisterRow]⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨u,hu⟩ := ihx
    obtain ⟨v,hv⟩ := ihy
    exact ⟨fun i=>u i+v i,by rw [evalRegisterRow_add,hu,hv]⟩
  | smul r x hx ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨fun i=>r*u i,by rw [evalRegisterRow_smul,hu]⟩

theorem eval_decodeRow {B:ℕ→Poly} (hd:∀j,(B j).natDegree=2^j)
    (hm:∀j,(B j).Monic) (j:ℕ) (W:Poly) (hw:W∈registerSpan B j) :
    evalRegisterRow B (j+1) (decodeRow B (j+1) W)=W := by
  obtain ⟨v,hv⟩ := registerSpan_has_row B j W hw
  have hh : ∀ i≤j+1, decodeRow B (j+1) W i=v i := by
    intro i hi
    rw [←hv]
    exact decodeRow_eval hd hm _ _ i hi
  rw [←hv] at hh -- keep inverse proof in row data by an explicit congruence
  rw [←hv]
  unfold evalRegisterRow
  rw [show decodeRow B (j+1) (C (v 0)+∑ i:Fin (j+1),C (v (i.val+1))*B i) 0=v 0 from hh 0 (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show decodeRow B (j+1) (C (v 0)+∑ k:Fin (j+1),C (v (k.val+1))*B k) (i.val+1)=v (i.val+1) from hh _ (by omega)]

end
end MF01.General
