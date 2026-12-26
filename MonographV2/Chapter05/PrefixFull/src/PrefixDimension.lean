import PrefixOpenLower
import PrefixActualTrace

open Polynomial Set Filter Topology
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds MultiplicationBudget.DropUnion
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom
noncomputable section

variable {k n h m j b r : ℕ} {V : Space ℝ} {p f g : ℝ[X]}

/-- The prefix uses k gates. Its productive history may be shorter, since a
redundant product can always be inserted. The continuation is unrestricted,
including redundant gates and arbitrary intermediate degrees. -/
def generalOutputs (A : Set (CutArray (2^k))) (m r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {y | ∃ n≤k, ∃ b:ℕ, ∃ V : Space ℝ, History b n V ∧
    (∃ P∈A, RepresentsSpace (2^k) V P) ∧
    ∃ j, k+j≤m ∧ ∃ B:ℕ,∃ p:ℝ[X], Capped B V j p ∧ p.natDegree=r ∧
      y = (fun i => p.coeff i.val)}

variable (F : IntermediateField ℚ ℝ)

/-- An upper count for the actual space after n gates, with a single
charge at gate k. Indices in the history count only productive gates. -/
private def BudgetFrom (k h n : ℕ) (V : Space ℝ) : Prop :=
  ∃ l≤n, ∃ b:ℕ, History b l V ∧ ∃ D : Finset ℕ, ∃ s : Finset ℝ, ∃ q:ℕ,
    Pivots V D ∧ D.card=l+2 ∧ 0∈D ∧ Defined (generated s) V ∧
    trRank (F:=F) s≤(q:ℕ∞) ∧ q+n+k*k≤h+n*n+k

variable {F}

private lemma start_budget {l:ℕ} (H : History b l V) (hl : l≤k)
    (small : CutSmall F h V) : BudgetFrom F k h k V := by
  obtain ⟨D,_,_,tr,piv,_,_⟩ := (history_budget H).data
  obtain ⟨s,hdef,hq⟩ := small
  exact ⟨l,hl,b,H,D,s,h,piv,tr.card,tr.fixed.1,hdef,hq,by omega⟩

private lemma next_budget (B : BudgetFrom F k h n V)
    (hf : f∈V) (hg : g∈V) : BudgetFrom F k h (n+1) (adjoin V (f*g)) := by
  classical
  obtain ⟨l,hl,b,H,D,s,q,piv,dc,zero,df,tr,price⟩ := B
  by_cases he : f*g∈V
  · have eq : adjoin V (f*g) = V :=
      le_antisymm (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr he)) le_sup_left
    rw [eq]
    exact ⟨l,by omega,b,H,D,s,q,piv,dc,zero,df,tr,by nlinarith⟩
  have history : History (max b (f*g).natDegree) (l+1) (adjoin V (f*g)) :=
    .step (history_raise_cap H (le_max_left ..)) hf hg (le_max_right ..) he
  obtain ⟨x,y,hx,hy,_,_,fresh,eq⟩ := normalize_pair (unit_mem H) hf hg he
  obtain ⟨v,u,hv,hz,_,mon,eu,ez,rows,adj,pnext⟩ := monic_remainder piv fresh zero
  obtain ⟨t,pt,dt⟩ := pay_fee_new hx hy piv hv df dc zero rfl mon eu ez rows adj
  have hr := trRank_add_new (F:=F) tr (show t.card≤t.card from le_rfl)
  rw [eq] at history ⊢
  refine ⟨l+1,by omega,_,history,_,_,q+t.card,pnext,?_,Finset.mem_insert_of_mem zero,dt,hr,?_⟩
  · rw [Finset.card_insert_of_notMem hz,dc]
  · nlinarith only [price,pt,hl]

private lemma readout_bound (B : BudgetFrom F k h n V) (prog : Capped b V j p)
    (degree : p.natDegree=r) (ind : AlgebraicIndependent F (fun i:Fin (r+1) => p.coeff i.val)) :
    r+k*k ≤ h+(n+j)*(n+j)+k+1 := by
  induction prog generalizing n with
  | finish hp =>
    obtain ⟨l,hl,_,_,D,s,q,piv,dc,_,df,tr,cost⟩ := B
    have := prefix_readout_low df piv hp degree ind tr
    simp only [Nat.add_zero]
    omega
  | @gate V j p f g hf hg cap rest ih =>
    have hnext := next_budget B hf hg
    have bound := ih hnext degree ind
    rw [show n+(j+1)=n+1+j by omega]
    exact bound

private lemma natural_form (v : r+k*k ≤ h+m*m+k+1) : r+k*(k-1) ≤ h+m*m+1 := by
  cases k with
  | zero => simpa using v
  | succ k =>
    rw [Nat.succ_sub_one]
    nlinarith only [v]

/-- The arbitrary-cut inequality, on the exact-degree image. -/
theorem arbitrary_cut_dimension {A : Set (CutArray (2^k))}
    (hA : Semi (fun P => P∈A)) (hDim : dimension A≤h)
    (realOpen : (interior (generalOutputs (k:=k) A m r)).Nonempty) :
    r+k*(k-1)≤h+m*m+1 := by
  obtain ⟨c,hc⟩ := family_cut_field_general hA hDim
  let _ : Countable (generated c) := generated_countable c
  have dense := independent_dense_over (generated c) (N:=r+1)
  obtain ⟨y,hy,hi⟩ := (dense_iff_inter_open.mp dense) _ isOpen_interior realOpen
  obtain ⟨l,hl,b,V,H,⟨P,hP,hrep⟩,j,hj,B,p,prog,hd,rfl⟩ := interior_subset hy
  have hit := readout_bound (start_budget H hl (hc P hP V hrep)) prog hd hi
  have le := Nat.mul_le_mul hj hj
  exact natural_form (by omega)

private lemma history_trim {A : Set CutMat} (H : FamilyHistory A b n V) :
    ∃ l ≤ n, History b l V := by
  induction H with
  | start => exact ⟨_,le_rfl,.start⟩
  | @step n V f g _ hf hg bound _ ih =>
    obtain ⟨l,hl,tr⟩ := ih
    by_cases hm : f*g∈V
    · rw [show adjoin V (f*g)=V from
        le_antisymm (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr hm)) le_sup_left]
      exact ⟨l,by omega,tr⟩
    exact ⟨_,Nat.succ_le_succ hl,.step tr hf hg bound hm⟩

lemma after_four {A : Set CutMat} (H : FamilyHistory A b n V) (hn : 4<n)
    (prog : Capped b V j p) :
    ∃ W : Space ℝ, ∃ l≤4, History b l W ∧
      (∃ P∈A,CutRep W P) ∧ Capped b W (n-4+j) p := by
  induction H generalizing j with
  | start => omega
  | @step n V f g old hf hg bound cut ih =>
    have rest := Capped.gate hf hg bound prog
    by_cases hk : n=4
    · obtain ⟨l,hl,hist⟩ := history_trim old
      exact ⟨V,l,by omega,hist,cut hk,by rwa [show n+1-4+j=j+1 by omega]⟩
    rw [show n+1-4+j=n-4+(j+1) by omega]
    exact ih (by omega) rest

theorem four_cut_dimension {A : Set CutMat} (hm : 6≤m)
    (hA : Semi (fun P => P∈A)) (hDim : dimension A≤h)
    (realOpen : (interior (familyOutputs A m r)).Nonempty) :
    r+12 ≤ h+m*m+1 := by
  obtain ⟨c,hc⟩ := family_cut_field hA hDim
  let _ : Countable (generated c) := generated_countable c
  have dense := independent_dense_over (generated c) (N:=r+1)
  obtain ⟨y,hy,hi⟩ := (dense_iff_inter_open.mp dense) _ isOpen_interior realOpen
  obtain ⟨n,hn,b,V,p,H,hp,hd,rfl⟩ := interior_subset hy
  change AlgebraicIndependent (generated c) (fun i:Fin (r+1) => p.coeff i.val) at hi
  by_cases hb : 4<n
  · obtain ⟨W,l,hl,hist,⟨P,hP,hrep⟩,prog⟩ := after_four H hb (Capped.finish hp)
    have hit := readout_bound (start_budget hist hl (hc P hP W hrep)) prog hd hi
    have le := Nat.mul_le_mul hn hn
    rw [show 4+(n-4+0) = n by omega] at hit
    omega
  · obtain ⟨l,hl,hist⟩ := history_trim H
    have hiQ : AlgebraicIndependent ℚ (fun i:Fin (r+1) => p.coeff i.val) :=
      AlgebraicIndependent.restrictScalars (algebraMap ℚ (generated c)).injective hi
    have upper := (history_budget hist).upper hp hiQ
    have bound := Nat.pow_le_pow_left (show l≤4 by omega) 2
    have lower := Nat.mul_le_mul hm hm
    omega

theorem fixed_space_caps {A : Set CutMat} (hA : Semi (fun P => P∈A)) (hz : dimension A≤0) :
    ((interior (familyOutputs A 6 r)).Nonempty → r≤25) ∧
    ((interior (familyOutputs A 7 r)).Nonempty → r≤38) ∧
    ((interior (familyOutputs A 8 r)).Nonempty → r≤53) := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have := four_cut_dimension (by decide) hA hz h <;> omega

#print axioms arbitrary_cut_dimension
#print axioms four_cut_dimension
#print axioms fixed_space_caps
end
end MF25.PrefixFreedom
