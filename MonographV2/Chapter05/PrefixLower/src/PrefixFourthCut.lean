import PrefixLowerEndpoint

/-! Above degree 16 no program can stop before the fourth cut.
A productive prefix of length at most four can be padded, and the two
descriptions of the coefficient image agree exactly at all table degrees. -/
open Polynomial Set
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds
namespace MF25.PrefixFreedom
noncomputable section
set_option maxHeartbeats 1200000
variable {A : Set CutMat} {n b j m r B : ℕ} {V : Space ℝ} {p : ℝ[X]}

lemma FamilyHistory.degree_bound (H : FamilyHistory A b n V) (hp : p∈V) :
    p.natDegree≤2^n := by
  induction H generalizing p with
  | start =>
    obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hp
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans ?_)
      ((natDegree_smul_le _ _).trans ?_)) <;> simp
  | @step n V f g _ left right _ _ ih =>
    obtain ⟨q,hq,c,rfl⟩ := split_mem hp
    have step := natDegree_mul_le (p:=f) (q:=g)
    have bound : (f*g).natDegree≤2^n+2^n := step.trans (Nat.add_le_add (ih left) (ih right))
    rw [pow_succ,mul_two]
    exact (natDegree_add_le _ _).trans (max_le ((ih hq).trans (Nat.le_add_right ..))
      ((natDegree_smul_le _ _).trans bound))

private lemma from_history (H : History b n V) (hn : n≤4) (inc : b≤B) :
    FamilyHistory A B n V := by
  induction H with
  | start => exact .start
  | step _ hf hg cap _ ih =>
    exact .step (ih (by omega)) hf hg (cap.trans inc) (fun he => (by omega : False).elim)

private lemma pad_prefix (H : FamilyHistory A b n V) (hn : n≤4) :
    FamilyHistory A b 4 V := by
  have pad (d : ℕ) (le : n+d≤4) : FamilyHistory A b (n+d) V := by
    induction d with
    | zero => exact H
    | succ d ih =>
      have eq : adjoin V ((0:ℝ[X])*0)=V :=
        le_antisymm (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr (by simp))) le_sup_left
      have next := FamilyHistory.step (ih (by omega)) V.zero_mem V.zero_mem
        (by simp) (fun he => (by omega : False).elim)
      rwa [eq] at next
  simpa only [Nat.add_sub_of_le hn] using pad (4-n) (by omega)

private lemma extend_cut (tail : Capped B V j p) (inc : B≤b)
    (H : FamilyHistory A b n V) (hn : 4≤n)
    (pick : n=4 → ∃ P∈A, CutRep V P) :
    ∃ W, FamilyHistory A b (n+j) W ∧ p∈W := by
  induction tail generalizing n with
  | finish hp => exact ⟨_,H,hp⟩
  | @gate V j p f g hf hg cap _ ih =>
    rw [show n+(j+1)=n+1+j by omega]
    exact ih (.step H hf hg (cap.trans inc) pick) (by omega) (fun e => (by omega : False).elim)

theorem fourth_cut_outputs (A : Set CutMat) (m : ℕ) (hr : 16<r) :
    familyOutputs A m r = generalOutputs (k:=4) A m r := by
  ext y
  constructor
  · rintro ⟨n,hn,b,V,p,H,hp,hd,rfl⟩
    have many : 4<n := by
      by_contra! le
      have deg := H.degree_bound hp
      have bound := Nat.pow_le_pow_right (by decide : 0<2) le
      omega
    obtain ⟨W,l,hl,hist,pick,rest⟩ := after_four H many (Capped.finish hp)
    exact ⟨l,hl,b,W,hist,pick,n-4+0,by omega,b,p,rest,hd,rfl⟩
  rintro ⟨n,hn,b,V,H,pick,j,hj,B,p,tail,hd,rfl⟩
  have base : FamilyHistory A (max b B) 4 V :=
    pad_prefix (from_history H hn (le_max_left ..)) hn
  obtain ⟨W,run,hp⟩ := extend_cut tail (le_max_right ..) base le_rfl (fun _ => pick)
  exact ⟨4+j,hj,max b B,W,p,run,hp,hd,rfl⟩

#print axioms fourth_cut_outputs
end
end MF25.PrefixFreedom
