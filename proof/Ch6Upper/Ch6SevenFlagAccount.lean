module
public import Ch6Upper.Ch6SevenFlagExceptionalHistory
public import KhanBounds.TrackCore
public import Ch6Upper.Ch6SevenFlagRemainderBridge
public import Ch6Upper.Ch6SevenFlagFeeBridge

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section
variable {K : Type} [Field K] [CharZero K]
  {V : Space K} {s : State} {T : Finset K}

/-- The low finite table also identifies the actual doubling exceptional
third-gate configuration without imposing any extra mathematical rule. -/
theorem third_case_table {s : State} (hs : s∈states 2) {a b : ℕ}
    (ha : a∈s.old) (hb : b∈s.old) (ht : 8≤a+b) :
    s.old={0,1,2,4} ∧ a=4 ∧ b=4 := by
  exact states2_sum_ge_8 hs ha hb ht

theorem actual_flag_payment {n : ℕ} (h : ActualTrail V s)
    (hlen : s.path.length=n) (hs : s∈states n)
    (df : Defined (generated T) V) {f g v u : K[X]}
    (data : NormalizedStep V s.old f g v u) :
    ∃ U : Finset K,U.card+gateLoss s.old f.natDegree g.natDegree (f*g-v).natDegree≤T.card+2*n ∧
      Defined (generated U) (adjoin V (f*g)) := by
  have hcard : s.old.card=n+2 := h.card.trans (congrArg (fun x=>x+2) hlen)
  have hleft := h.pivots.mem data.left.mem data.left.normal.ne_zero
  have hright := h.pivots.mem data.right.mem data.right.normal.ne_zero
  have hsum : (f*g-v).natDegree≤f.natDegree+g.natDegree :=
    data.le.trans_eq (natDegree_mul data.left.normal.ne_zero data.right.normal.ne_zero)
  by_cases he : s.old={0,1,2,4,8,16} ∧ f.natDegree=8 ∧ g.natDegree=8 ∧ (f*g-v).natDegree=12
  · obtain ⟨hD,hf,hg,hz⟩ := he
    have hn : n=4 := by
      rw [hD] at hcard
      have hh : ({0,1,2,4,8,16}:Finset ℕ).card=6 := by decide
      omega
    have hs4 : s∈states 4 := hn ▸ hs
    rw [hn]
    have hthree : gateLoss s.old f.natDegree g.natDegree (f*g-v).natDegree=3 := by
      rw [hD,hf,hg,hz]
      decide +kernel
    rw [hthree]
    exact exceptional_payment_from_trail h hs4 hD df data hf hg
  have hthird (hh : s.old.card-2=2 ∧ (f*g-v).natDegree=8) :
      s.old={0,1,2,4} ∧ f.natDegree=4 ∧ g.natDegree=4 := by
    have hn : n=2 := by omega
    have hs2 : s∈states 2 := hn ▸ hs
    exact third_case_table hs2 hleft hright (by omega)
  have hloss := gateLoss_le_fee_except s.old n f.natDegree g.natDegree (f*g-v).natDegree
    hcard hthird he
  obtain ⟨U,hpay,hdef⟩ := pay_fee_ch6 data.left data.right h.pivots data.correction df hcard h.fixed.1
    rfl data.monic data.normalized data.degree data.rows data.span_eq
  exact ⟨U,by omega,hdef⟩

/-- The first rejected prefix is still a rigorous dimension obstruction:
after loss eight is reached we need not test future extra savings.
The ordinary actual normalized gate budget maintains that saved amount. -/
def FlagAccount (n : ℕ) (V : Space K) : Prop :=
  ∃ (s : State) (T : Finset K), ActualTrail V s ∧ s.path.length=n ∧
    Defined (generated T) V ∧ T.card+min s.loss 8+n≤n^2 ∧
    (8≤s.loss ∨ s∈states n)

theorem FlagAccount.advance {n : ℕ} (h : FlagAccount n V)
    {p q : K[X]} (hp : p∈V) (hq : q∈V) (ord : q.natDegree≤p.natDegree)
    (hfresh : p*q∉V) : FlagAccount (n+1) (adjoin V (p*q)) := by
  obtain ⟨s,T,tr,hn,df,pay,live⟩ := h
  obtain ⟨f,g,hf,hg,ef,eg,out,eq⟩ :=
    normalize_pair tr.inputs_mem.1 hp hq hfresh
  obtain ⟨v,u,hv,hz,zle,mon,eu,ez,rows,adj,pnext⟩ :=
    monic_remainder_ch6 tr.pivots out tr.fixed.1
  let data : NormalizedStep V s.old f g v u :=
    ⟨hf,hg,by omega,out,hv,hz,zle,mon,eu,ez,rows,adj,pnext⟩
  let t := addEdge s f.natDegree g.natDegree (f*g-v).natDegree
  have ht : ActualTrail (adjoin V (f*g)) t := tr.step data
  have hlen : t.path.length=n+1 := by simp [t,addEdge,hn]
  have hmono : s.loss≤t.loss := by simp [t,addEdge]
  rw [eq]
  rcases live with bad|good
  · have hcard : s.old.card=n+2 := tr.card.trans (congrArg (fun x=>x+2) hn)
    obtain ⟨U,hU,dU⟩ := pay_fee_ch6 hf hg tr.pivots hv df hcard tr.fixed.1 rfl mon eu ez rows adj
    have htbad : 8≤t.loss := bad.trans hmono
    rw [min_eq_right bad] at pay
    exact ⟨t,U,ht,hlen,dU,by rw [min_eq_right htbad]; nlinarith,Or.inl htbad⟩
  · obtain ⟨U,hU,dU⟩ := actual_flag_payment tr hn good df data
    change U.card+gateLoss s.old f.natDegree g.natDegree (f*g-v).natDegree≤T.card+2*n at hU
    by_cases bad : 8≤s.loss
    · have htbad : 8≤t.loss := bad.trans hmono
      rw [min_eq_right bad] at pay
      exact ⟨t,U,ht,hlen,dU,by rw [min_eq_right htbad]; nlinarith,Or.inl htbad⟩
    have hold : s.loss≤8 := by omega
    rw [min_eq_left hold] at pay
    have hpay' : U.card+t.loss+(n+1)≤(n+1)^2 := by
      change U.card+(s.loss+gateLoss s.old f.natDegree g.natDegree (f*g-v).natDegree)+(n+1)≤(n+1)^2
      nlinarith
    have hbound : U.card+min t.loss 8+(n+1)≤(n+1)^2 := by
      have := min_le_left t.loss 8
      omega
    refine ⟨t,U,ht,hlen,dU,hbound,?_⟩
    by_cases htbad : 8≤t.loss
    · exact Or.inl htbad
    · exact Or.inr (tr.next_in_states good data (by change t.loss≤7; omega))

theorem history_flag_account {b n : ℕ} (h : History b n V) : FlagAccount n V := by
  induction h with
  | start =>
    exact ⟨MF25.SevenFlag.start,∅,ActualTrail.start,rfl,inputs_defined _,by simp [MF25.SevenFlag.start],
      Or.inr (by decide +kernel)⟩
  | @step n V p q _ h₁ h₂ _ out ih =>
    rcases le_total q.natDegree p.natDegree with le|le
    · exact ih.advance h₁ h₂ le out
    rw [mul_comm] at out ⊢
    exact ih.advance h₂ h₁ le out

/-- Every actual independent coefficient target of degree at least 43
with seven nonredundant products belongs to the single printed flag.
This conclusion concerns the same physical history, not merely a
possible pivot list independent of its realization. -/
theorem actual_seven_independent_flag {b r : ℕ} (h : History b 7 V)
    {p : K[X]} (hp : p∈V) (hd : p.natDegree=r) (hbig : 43≤r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1)=>p.coeff j.val)) :
    ∃ s, ActualTrail V s ∧ s∈states 7 ∧ r=44 ∧ s.path=onlyPath ∧ s.loss=6 := by
  obtain ⟨s,T,tr,hlen,df,pay,live⟩ := history_flag_account h
  have hcard : s.old.card=9 := by rw [tr.card,hlen]
  have cnt := actual_readout_low df tr.pivots hp hd hi
  by_cases bad : 8≤s.loss
  · rw [min_eq_right bad] at pay
    omega
  have hs := live.resolve_left bad
  have hsmall : s.loss≤8 := by omega
  rw [min_eq_left hsmall] at pay
  have hr : r∈s.old := by
    have hn : p≠0 := by intro he; rw [he,natDegree_zero] at hd; omega
    exact hd ▸ tr.pivots.mem hp hn
  have hterm : r+s.loss+high s.old r≤50 := by omega
  obtain ⟨hr,he,hl⟩ := only_survivor hs hr hbig hterm
  exact ⟨s,tr,hs,hr,he,hl⟩

#print axioms actual_flag_payment
#print axioms history_flag_account
#print axioms actual_seven_independent_flag

end
end MF25.SevenFlag
