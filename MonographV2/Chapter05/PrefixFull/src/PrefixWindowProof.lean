import PrefixWindowTrace
import PrefixQuadratic

open MultiplicationBudget
open Polynomial MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve

set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom.WindowProof
open Screen
noncomputable section

private lemma previous_push {D : Finset ℕ} {s : Node} {z : ℕ} (hs : Describes s D)
    (hz : z ∉ D) (a c : ℕ) : previous (push s a z c) = s.ds.headD 0 := by
  have aux (ds : List ℕ) (hn : z∉ds) :
      (if (put z ds).headD 0 == z then (put z ds).tail.headD 0
        else (put z ds).headD 0) = ds.headD 0 := by
    cases ds with
    | nil => simp [put]
    | cons x xs =>
      have hne : x ≠ z := fun h => hn (List.mem_cons.mpr (Or.inl h.symm))
      rw [put]
      split
      · simp
      · simp [hne]
  exact aux s.ds (fun h => hz (hs.mem.mp h))

variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra ℚ F] [Algebra F K] [IsScalarTower ℚ F K]
variable {V : Space K} {p f g : K[X]} {D : Finset ℕ} {s : Finset K}
variable {h L m k b j r z e e0 A : ℕ}

private theorem parallel_cost (tr : PrefixRecorded F h V D k e s)
    (unit : (1:K[X]) ∈ V) (par : LowParallel V p j A) (hj : 0<j)
    (hi : AlgebraicIndependent F (fun i:Fin (r+1) => p.coeff i.val)) (hle : e0≤e)
    (d:ℕ) (hd:d≤1) (cut : d=1 → p.natDegree=r ∧ MissingSquare V r) :
    r+e0+d ≤ k*k+qcap (k+1) j+1 := by
  obtain ⟨q,hq,hcost⟩ := tr.cost
  obtain ⟨B⟩ := positive_basis tr.piv tr.field tr.track.fixed.1
    (show D.card=(k+1)+1 from tr.track.card) unit
  have hc := parallel_readout_rank_repr B unit par.repr hi hq d hj hd cut
  unfold quadFeeCap at hc
  nlinarith only [hc,hcost,hle]

omit [CharZero K] in
private theorem top_square_gap (piv : Pivots V D) {node:Node}
    (hs : Describes node D) (pos : 0<node.ds.headD 0)
    (hr : r<2*node.ds.headD 0) : MissingSquare V r := by
  have head : node.ds.headD 0 ∈ D := by
    apply hs.mem.mp
    cases ht : node.ds with
    | nil => rw [ht] at pos;exact (lt_irrefl _ pos).elim
    | cons y ys => exact List.mem_cons_self
  obtain ⟨v,hv,_,eq⟩ := (piv _).mp head
  refine ⟨node.ds.headD 0,pos,hr,?_,v,hv,eq⟩
  intro w hw
  by_cases hn:w=0
  · simp [hn]
  exact desc_head hs.desc (hs.mem.mpr (piv.mem hw hn))

/-- The test inspects only the final two earlier gates. If their small rows
can still supply the suffix inputs, all terms are represented over that
earlier space at once. Otherwise the corresponding rank test is skipped. -/
private theorem terminal_impossible
    (check : checkedWindow (k+1) L h=true) (hk : 5≤k) (hL0 : 8≤L) (hL : L≤r)
    (big : k^2+1<r) (wide : k^2+k≤L+max 2 (12-h))
    (tr : ActualTrace F h k V D e s)
    (hf : Clean V f) (hg : Clean V g) (ok : Choice D f.natDegree g.natDegree z)
    (cap : RepeatBound D f.natDegree g.natDegree z) (hit : r∈insert z D) (hzr : z≤r)
    (cost : r+paid h k e+fee D k f.natDegree g.natDegree z+rank (insert z D) r≤(k+1)*(k+1)+1)
    (hp : p∈adjoin V (f*g)) (out:p∉V) (hd:p.natDegree=r)
    (hi : AlgebraicIndependent F (fun i:Fin (r+1) => p.coeff i.val)) : False := by
  obtain ⟨_,hist⟩ := tr.history
  have large : k^2+k ≤ r+e := by
    have := tr.record.track.saved (by omega)
    have := tr.record.track.after_paid hk
    omega
  obtain ⟨ha,hmajor⟩ := last_major tr.record (unit_mem hist) hf hg hp out hd hi large
  have win := last_fits tr.record.track ha hmajor (by omega) hL0 hL
  have growth : L ≤ top D * 2^((k+1)-k) := by
    rw [show k+1-k=1 by omega,pow_one]
    have h := Finset.le_sup (f:=id) hit
    exact hL.trans (h.trans ((top_step_le ok).trans_eq (by ring)))
  have ba : L+e ≤ (k+1)*(k+1)+1 := by have := paid_ge h k e;omega
  have par0 := init_parallel hf.mem hg.mem ok.ord hp
  have shape0 := tr.record.track
  cases tr with
  | start => omega
  | @step n e1 z1 V1 D1 s1 s0 f1 g1 old1 hf1 hg1 ok1 cap1 gap1 rec0 lowread1 low1 =>
    have win1 := win.back old1.record.track ok1
    have growth1 := old_growth ok1 (by omega) growth
    have ba1 := paid_ge h n e1
    have unused : ¬(r<z1 ∧ f.natDegree+g.natDegree<z1) := by
      rintro ⟨hz,hsum⟩
      exact unused_penultimate old1 low1 hf.mem hg.mem hp hd hz hsum big hi
    have shape1 := old1.record.track
    obtain ⟨_,hist1⟩ := old1.history
    cases old1 with
    | start => omega
    | @step u e2 z2 V2 D2 s2 s1 f2 g2 old2 hf2 hg2 ok2 cap2 gap2 rec1 lowread2 low2 =>
      have win2 := win1.back old2.record.track ok2
      have growth2 := old_growth ok2 (by omega) growth1
      have ba2 := paid_ge h u e2
      obtain ⟨t,R2⟩ := trimmed_of_trace check old2 (by omega) (by omega) growth2 win2
      obtain ⟨c2,R1⟩ := R2.extend (by omega) win2 win1 gap2 old2.record.track.card
        old2.record.track.fixed.1 ok2 cap2 (by omega) growth1
      obtain ⟨c1,R0⟩ := R1.extend (by omega) win1 win gap1 shape1.card
        shape1.fixed.1 ok1 cap1 (by omega) growth
      have rejected := (R0.terminal_ready ha hL hmajor).terminal win shape0.card shape0.fixed.1 ok cap hit hL hzr cost
      let t1 := push t f2.natDegree z2 c2
      let t0 := push t1 f1.natDegree z1 c1
      let a1 := max f.natDegree f1.natDegree
      let zmin := min z z1
      have par1 (ha1 : a1<zmin) : LowParallel (adjoin V2 (f2*g2)) p 2 a1 :=
        peel_parallel par0 hf1.mem hg1.mem ok1.ord low1 (lt_of_lt_of_le ha1 (min_le_right ..))
      have previousEq : previous t0 = t1.ds.headD 0 := previous_push R1.pivots ok1.fresh _ _
      change tighter t0 (u+2) f.natDegree g.natDegree z r = true at rejected
      simp only [tighter,stop,parallel,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at rejected
      rcases rejected with (bad|⟨h2,hcase⟩)|⟨⟨⟨h2,pos⟩,overshoot⟩,hb⟩
      · exact unused bad
      · have P := par1 h2
        rcases hcase with hb|⟨h3,hb⟩
        · have cnt := parallel_cost rec1 (unit_mem hist1) P (by decide) hi R1.bound 0
            (by decide) (by intro he;contradiction)
          change (u+1)*(u+1)+qcap (u+2) 2+1 < r+t1.loss at hb
          change r+t1.loss+0 ≤ (u+1)*(u+1)+qcap (u+2) 2+1 at cnt
          omega
        · have h3' : max a1 f2.natDegree < z2 := lt_of_lt_of_le h3 (min_le_right ..)
          have P2 := peel_parallel P hf2.mem hg2.mem ok2.ord low2 h3'
          obtain ⟨_,hist2⟩ := old2.history
          have cnt := parallel_cost old2.record (unit_mem hist2) P2 (by decide) hi R2.bound 0
            (by decide) (by intro he;contradiction)
          change u*u+qcap (u+1) 3+1 < r+t.loss at hb
          exact hb.not_ge cnt
      · rw [previousEq] at pos overshoot
        have missing := top_square_gap rec1.piv R1.pivots pos overshoot
        have cnt := parallel_cost rec1 (unit_mem hist1) (par1 h2) (by decide) hi R1.bound 1
          (by decide) (fun _ => ⟨hd,missing⟩)
        change (u+1)*(u+1)+qcap (u+2) 2 < r+t1.loss at hb
        change r+t1.loss+1 ≤ (u+1)*(u+1)+qcap (u+2) 2+1 at cnt
        omega

theorem checked_excludes (check : checkedWindow m L h=true) (hm : 6≤m) (hL0 : 8≤L)
    (hL : L≤r) (big : (m-1)^2+1<r) (wide : (m-1)^2+(m-1)≤L+max 2 (12-h))
    (H : PrefixHistory F h b m V) (hp : p∈V) (hd : p.natDegree=r)
    (hi : AlgebraicIndependent F (fun i:Fin (r+1) => p.coeff i.val)) : False := by
  obtain ⟨D,e,s,tr⟩ := H.trace
  have hiQ : AlgebraicIndependent ℚ (fun i:Fin (r+1)=>p.coeff i.val) :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ F).injective hi
  cases tr with
  | start => omega
  | @step n e z V D s t f g old hf hg ok cap gap rec readlow low =>
    rw [show n+1-1=n by omega] at big wide
    have hout : p∉V := by
      intro hit
      obtain ⟨_,hist⟩ := old.history
      have := (history_budget hist).upper hit hiQ
      omega
    have hn : p≠0 := fun he => hout (he ▸ V.zero_mem)
    have hr := rec.piv.mem hp hn
    rw [hd] at hr
    have hz := readlow p hp hout
    rw [hd] at hz
    obtain ⟨q,hq,hcost⟩ := rec.cost
    have cnt := prefix_readout_low rec.field rec.piv hp hd hi hq
    rw [rec.track.card] at cnt
    exact terminal_impossible check (by omega) hL0 hL big wide old hf hg ok cap hr hz
      (by nlinarith only [cnt,hcost]) hp hout hd hi

private lemma uncharged_history {K : Type} [Field K] [CharZero K]
    {b n : ℕ} {V : Space K} (H : History b n V) : PrefixHistory ℚ 12 b n V := by
  induction H with
  | start => exact .start
  | @step n V f g old left right bound fresh ih =>
    refine .step ih left right bound fresh ?_
    intro eq
    obtain ⟨_,_,s,_,_,df,cost⟩ := (history_budget old).data
    refine ⟨s,df,?_⟩
    have card : s.card ≤ 12 := by rw [eq] at cost;omega
    have rk := (AlgebraicIndependent.matroid ℚ K).eRk_le_encard (s:Set K)
    rw [Set.encard_coe_eq_coe_finsetCard] at rk
    exact rk.trans (by exact_mod_cast card)

theorem upper_eleven (check : checkedWindow 11 109 12=true) :
    MultiplicationBudget.AlgebraicBoundary.D 11 ≤ 108 := by
    by_contra! hD
    obtain ⟨K,_,_,p,k,V,hk,H,hp,hd,hi⟩ := (MultiplicationBudget.ReverseBounds.point_at_D 11).history
    have eq : k=11 := by
      by_contra ne
      have h₁ := Nat.pow_le_pow_left (show k≤10 by omega) 2
      have h₂ := (history_budget H).upper hp hi
      omega
    subst k
    exact checked_excludes check (by decide) (by decide) (by omega) (by omega) (by decide)
      (uncharged_history H) hp hd hi

#print axioms checked_excludes
#print axioms upper_eleven
end
end MF25.PrefixFreedom.WindowProof
