module
public import AdaptiveEnd
public import OriginalUniformEta
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags
noncomputable section
variable {K:Type} [Field K] [CharZero K]
variable {P:Route K} {n bound p_cut:ℕ}

/-- Direct original inputs: p+1 is the actual preparation-p interval
index. The unused dummy index 1 can be set to interval 2. Source choices
are made on the actual current state, not fixed before previous preps. -/
def RawSourcePolicy (g:ℕ) (L:ℕ→ℝ) (b_start:ℕ→ℕ) : Prop :=
  let D:=⌈128*((n:ℝ)/logTwo n)⌉₊+1
  let Kreal:=(n:ℝ)/logTwo n
  ∀ p, p∈Icc 1 g → ∀ (before:Reach P (b_start (p+1))) (M:ℕ) (G:ℕ→Finset ℕ),
    (0<M ∧ (before.val.filter (fun a=>M<a)).card<D ∧ D≤(before.val.filter (fun a=>M≤a)).card) →
    (∀ i∈Icc 1 (p-1),
      (L i*Kreal/2≤((G i).card:ℝ) ∧ ((G i).card:ℝ)≤2*L i*Kreal) ∧
      (G i⊆before.val ∧ ∀ z∈G i,0<z ∧ z≤M)) →
    (↑(Icc 1 (p-1)):Set ℕ).PairwiseDisjoint G →
    ∃ A:Finset ℕ,0<A.card ∧
      (L p*Kreal/2≤(A.card:ℝ) ∧ (A.card:ℝ)≤2*L p*Kreal) ∧
      (A⊆before.val ∧ ∀ z∈A,0<z ∧ z≤M) ∧
      (∀ i∈Icc 1 (p-1),Disjoint (G i) A) ∧
      (p=g→(n:ℝ)/2≤((sourceUnionOne (p-1) G∪A).card:ℝ))

/-- Quantitative original ROLLING-POOLS (1) from the actual source policy
and arbitrary given chronological preparation intervals of capacity LK/4.
There is no externally supplied GateWindow, checked trace, source
partition, global cost/target, or already constructed retained law.
Actual original D-th positive pivot at initial prep is supplied as in the
manuscript; all later thresholds follow from the actual execution. -/
theorem original_rolling_pools_one
    (valid:P.Valid bound n) (hp_cut:p_cut≤n)
    (hn:N₀_sched≤(n:ℝ)) (g:ℕ) (hg:1≤g)
    (L:ℕ→ℝ) (hL_g:(2:ℝ)^(2^22:ℕ)≤L g) (hL_1:L 1≤logTwo n)
    (hscale:∀ p,1≤p→p<g→(3/2:ℝ)*L (p+1)≤L p)
    (b_start b_end:ℕ→ℕ)
    (hb_range:∀ p∈Icc 1 (g+1), b_start p<b_end p ∧ b_end p≤p_cut)
    (chron:∀ p,1≤p→p<g→b_end (p+1)≤b_start (p+2))
    (hcapacity:∀ p∈Icc 1 g,L p*((n:ℝ)/logTwo n)/4≤
       ((availGates P ((n:ℝ)/logTwo n) (b_start (p+1)) (b_end (p+1))).card:ℝ))
    (first:Reach P (b_start 2))
    (hfirst:∃ M:ℕ,0<M ∧
      (first.val.filter (fun a=>M<a)).card<⌈128*((n:ℝ)/logTwo n)⌉₊+1 ∧
      ⌈128*((n:ℝ)/logTwo n)⌉₊+1≤(first.val.filter (fun a=>M≤a)).card)
    (policy:RawSourcePolicy (P:=P) (n:=n) g L b_start) :
    ∃ (sched:OriginalPrepSchedule P n p_cut (128*L g)),
      sched.g=g ∧ sched.L=L ∧ sched.b_start=b_start ∧ sched.b_end=b_end ∧
      ∃ (chron':∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
        (first':Reach P (sched.b_start 2)),
        first'.val=first.val ∧
        ∃ pref:AdaptivePrefix valid hp_cut sched chron' first' sched.g,
          OriginalOneConclusions valid hp_cut sched chron' first' pref := by
  classical
  have hLgpos:0<L g:=(by positivity : (0:ℝ)<2^(2^22:ℕ)).trans_le hL_g
  have hbwd:∀ k p,1≤p→p+k=g→L g≤L p := by
    intro k
    induction k with
    | zero =>
      intro p hp hpk
      have he:p=g:=by omega
      rw [he]
    | succ k ih =>
      intro p hp hpk
      have h:=ih (p+1) (by omega) (by omega)
      have hst:=hscale p hp (by omega)
      linarith only [h,hst,hLgpos]
  have hAll:∀ p∈Icc 1 g,L g≤L p:=by
    intro p hp
    have h:=mem_Icc.1 hp
    exact hbwd (g-p) p h.1 (by omega)
  have hLpos:∀ p∈Icc 1 g,0<L p:=fun p hp=>hLgpos.trans_le (hAll p hp)
  have hu:∀ p∈Icc 1 g,L p≤L 1 := by
    intro p
    induction p with
    | zero => intro hp; simp at hp
    | succ k ih =>
      intro hp
      by_cases he:k=0
      · subst k; exact le_rfl
      · have h1:=ih (mem_Icc.2 ⟨by omega,by have:=(mem_Icc.1 hp).2; omega⟩)
        have h2:=hscale k (by omega) (by have:=(mem_Icc.1 hp).2; omega)
        linarith only [h1,h2,hLpos (k+1) hp]
  have hlog:∀ p∈Icc 1 g,(2:ℝ)^22≤logTwo (L p):=by
    intro p hp
    have h:=Real.log_le_log (by positivity : (0:ℝ)<2^(2^22:ℕ)) (hL_g.trans (hAll p hp))
    rw [Real.log_pow] at h
    unfold logTwo
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
    norm_num at h ⊢
    exact h
  obtain ⟨sched,hg',hL',hstart,hend⟩:=original_prep_schedule_exists P n p_cut g (128*L g) L b_start b_end
    hn hg hLpos hlog (fun p hp=>(hu p hp).trans hL_1) (by linarith)
    hscale (fun p hp=>⟨Nat.zero_le _,hb_range p hp⟩) hcapacity
  let chron' : ∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2) :=
    by simpa [hg',hstart,hend] using chron
  let first' : Reach P (sched.b_start 2):=
    ⟨first.val,by simpa [hstart] using first.property⟩
  have hfirst':∃ M,ActualDth sched first'.val M:=by
    simpa [ActualDth,first',sched.hD_eq] using hfirst
  have pol':OriginalSourcePolicy sched:=by
    simpa [OriginalSourcePolicy,ActualDth,SourceSizeOK,SourceBeforeOK,origK,hg',hL',hstart,sched.hD_eq,RawSourcePolicy] using policy
  obtain ⟨pref,hpref⟩:=original_rolling_adaptive_one valid hp_cut sched chron' first' hn (by positivity) pol' hfirst'
  exact ⟨sched,hg',hL',hstart,hend,chron',first',rfl,pref,hpref⟩
#print axioms original_rolling_pools_one
end
end MultiplicationBudget.RollingFourier
