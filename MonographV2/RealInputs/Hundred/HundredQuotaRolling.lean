import HundredRestrictedEnd
import AvailableQuotas

/-! Sequential preparation with specified counts. The two extension
proofs retain the witnesses and cardinalities from RestrictedFirstNext.
The count invariant replaces any assumption about the ability to supply
new source values after an actual execution. -/

namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags
noncomputable section
variable {K:Type} [Field K] [CharZero K]
variable {P:Route K} {n bound p_cut:ℕ} {s_real:ℝ}
variable (valid:P.Valid bound n) (hp_cut:p_cut≤n)
variable (sched:OriginalPrepSchedule P n p_cut s_real)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open SourceCapacity

/-- Only the cardinality, and not the elements, is prescribed in advance. -/
def SizedSource (p:ℕ) (before:Finset ℕ) (M:ℕ) (G:ℕ→Finset ℕ) (q:ℕ) : Prop :=
  ∃ A:Finset ℕ,A.card=q ∧ 0<A.card ∧ SourceSizeOK sched p A ∧ SourceBeforeOK before A M ∧
    (∀ i∈Icc 1 (p-1),Disjoint (G i) A) ∧
    (p=sched.g→(n:ℝ)/2≤((sourceUnionOne (p-1) G∪A).card:ℝ))

/-- Source counts and the cut indices, with the same widths and total
as in the original Fourier estimate. -/
def QuotaPlan (q : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 1 sched.g, 0 < q i ∧
    (sched.L i * origK (n:=n) / 2 ≤ (q i:ℝ) ∧ (q i:ℝ) ≤ 2*sched.L i*origK (n:=n))) ∧
  (∀ k < sched.g, SourceCapacity.total q (k+1) + sched.D ≤ sched.b_start (k+2) + 2) ∧
  (n:ℝ)/2 ≤ (SourceCapacity.total q sched.g : ℝ)

include valid hp_cut in
theorem quota_choice (q:ℕ→ℕ) (plan:QuotaPlan sched q) (k:ℕ) (hk:k<sched.g)
    (before:Reach P (sched.b_start (k+1+1))) (G:ℕ→Finset ℕ)
    (past:(spent G k).card=SourceCapacity.total q k) :
    ∃ M,ActualDth sched before.val M ∧
      SizedSource sched (k+1) before.val M G (q (k+1)) := by
  have hs := sched.hb_range (k+2) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hi : sched.b_start (k+1+1) ≤ n := hs.2.1.le.trans (hs.2.2.trans hp_cut)
  have count := before.property.reached.card valid hi
  have room : SourceCapacity.total q (k+1) + sched.D ≤ before.val.card := by
    rw [count]
    exact plan.2.1 k hk
  obtain ⟨pos,limits⟩ := plan.1 (k+1) (mem_Icc.mpr ⟨by omega,hk⟩)
  have enough : sched.D ≤ (before.val.filter (fun a => 0<a)).card := by
    rw [SourceCapacity.total_step] at room
    have split := Finset.card_filter_add_card_filter_not (s:=before.val) (fun a => 0<a)
    have few : (before.val.filter (fun a => ¬ 0<a)).card ≤ 1 :=
      card_le_one.mpr (fun a ha b hb => by rw [mem_filter] at ha hb;omega)
    omega
  have dpos : 1 ≤ sched.D := by rw [sched.hD_eq];omega
  obtain ⟨M,hM,hlo,hhi⟩ := exists_dth_largest_pos before.val sched.D dpos enough
  have rank : SourceCapacity.Threshold sched.D before.val M := ⟨hM,hlo,hhi⟩
  obtain ⟨A,size,sub,small,sep,countedUnion⟩ := SourceCapacity.next_quota rank past room
  refine ⟨M,⟨hM,hlo,hhi⟩,A,size,by omega,?_,⟨sub,small⟩,?_,?_⟩
  · unfold SourceSizeOK
    rw [size]
    exact limits
  · exact sep
  · intro last
    change (n:ℝ)/2 ≤ ((spent G k ∪ A).card : ℝ)
    rw [countedUnion,last]
    exact plan.2.2

private theorem first_with_size (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    (first:Reach P (sched.b_start 2)) (goal:ℕ)
    (hfirst:∃ M, ActualDth sched first.val M ∧
      SizedSource sched 1 first.val M (fun _=>∅) goal) :
    ∃ pref:AdaptivePrefix valid hp_cut sched chron first 1, (pref.G 1).card=goal := by
  classical
  have hp1 : 1∈Icc 1 sched.g:=mem_Icc.2 ⟨le_rfl,sched.hg_ge⟩
  obtain ⟨M,hM, A,hsize,hApos,hAsz,hA,hdisj,hfull⟩:=hfirst
  let G : ℕ→Finset ℕ := fun i=>if i=1 then A else ∅
  have hG1 : G 1=A:=by simp [G]
  have hGc : ((G 1)∪G 1).card≤n:=by
    rw [hG1,union_self]
    exact prep_support_bound valid hp_cut sched hs hp1 first A hA.1
  obtain ⟨act,Mlaw,r,pt,pos,Rrows,hs_sub,hM_end,hr,hout,hpack,hsmall,hatom,hpair,hRnn,hRsum,hpos,hact,hdef,hrow⟩:=
    orig_run_prep_block_first_v4 valid hp_cut hn hs sched G first
      (by rw [hG1]; exact hApos) (by rw [hG1]; exact hAsz.1) hGc
      (by rw [hG1]; exact hA.1) (by rw [hG1]; exact hA.2) hM.2.2
  let seg : OriginalSegment valid sched 1 := {
    hp:=hp1
    before:=first
    act:=act
    pos:=pos
    Rrows:=Rrows
    hRnn:=by simpa [prepLevels] using hRnn
    hRsum:=by simpa [prepLevels] using hRsum
    hpos:=by simpa [prepLevels,origK] using hpos
    hact:=by simpa [prepLevels] using hact
    hdef:=by simpa [prepLevels,origK,originalDeficient] using hdef }
  let tbl:=StageTable.singleton valid sched seg
  have htbl : ∀ hp:1∈Icc 1 1,tbl 1 hp=seg:=fun _=>rfl
  have hMpos : 0<M:=hM.1
  have hMle : M≤2^(sched.d 1)*M:=Nat.le_mul_of_pos_left M (Nat.one_le_pow _ _ (by omega))
  refine ⟨{
    hk:=le_rfl,hkg:=sched.hg_ge,tbl:=tbl,
    coherent:=StageTable.singleton_coherent valid hp_cut sched chron sched.hg_ge seg,
    first_eq:=rfl,G:=G,M:=2^(sched.d 1)*M,Mpos:=by positivity,
    hM:=?_,sourceSize:=?_,sourceStart:=?_,sourceCurrent:=?_,disjoint:=?_,fullUnion:=?_,
    law:=Mlaw,r:=r,trace:=pt,card:=by simpa [prepLevels,origK] using hr.2.1,
    support:=?_,small:=by simpa [prepLevels,origK] using hsmall,
    atom:=by simpa [prepLevels,origK] using hatom,pair:=by simpa [prepLevels,origK] using hpair,
    rows:=?_ },(congrArg Finset.card hG1).trans hsize⟩
  · rw [htbl]
    exact hM_end
  · intro p hp
    have he:p=1:=by have:=mem_Icc.1 hp; omega
    subst p; rw [hG1]; exact ⟨hApos,hAsz⟩
  · intro p hp
    have he:p=1:=by have:=mem_Icc.1 hp; omega
    subst p; rw [htbl,hG1]; exact ⟨M,hM,hA⟩
  · intro p hp
    have he:p=1:=by have:=mem_Icc.1 hp; omega
    subst p; rw [htbl,hG1]
    exact ⟨hA.1.trans hs_sub,fun z hz=>⟨(hA.2 z hz).1,(hA.2 z hz).2.trans hMle⟩⟩
  · intro i hi j hj hij
    have hi':i=1:=by have:=mem_Icc.1 hi; omega
    have hj':j=1:=by have:=mem_Icc.1 hj; omega
    exact (hij (hi'.trans hj'.symm)).elim
  · intro he
    have h:=hfull he
    have heq:sourceUnionOne 1 G=A:=by simp [sourceUnionOne,indices,G]
    rw [heq]
    simpa [sourceUnionOne,indices] using h
  · intro a
    obtain ⟨x,hx,hxp⟩:=hout
    rw [htbl]
    exact ⟨x a,hx a,hxp a⟩
  · intro h hh tr htr
    obtain ⟨hprep,hlev1,hlev2,hrel,herr,heps⟩:=hrow h hh tr htr
    have hp:tr.prep∈Icc 1 1:=by simp [hprep]
    have hrw:StageTable.rows valid sched tbl tr.prep tr.level=Rrows tr.level:=by
      rw [hprep]
      unfold StageTable.rows
      split_ifs with h
      · rw [htbl]
      · exact False.elim (h (mem_Icc.2 ⟨le_rfl,le_rfl⟩))
    refine ⟨hp,by simp [hprep,prepLevels,hlev1,hlev2],hrel,herr,?_⟩
    simp only [origK,hrw]
    simpa [hprep] using heps

private theorem next_with_size (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    (first:Reach P (sched.b_start 2))
    {k:ℕ} (hk':k<sched.g) (pref:AdaptivePrefix valid hp_cut sched chron first k)
    (goal:ℕ)
    (hnext:∃ M, ActualDth sched (nextBefore valid hp_cut sched chron first hk' pref).val M ∧
      SizedSource sched (k+1) (nextBefore valid hp_cut sched chron first hk' pref).val M pref.G goal) :
    ∃ extended:AdaptivePrefix valid hp_cut sched chron first (k+1),
      (∀ i,i≤k→extended.G i=pref.G i) ∧ (extended.G (k+1)).card=goal := by
  classical
  have hk:=pref.hk
  have hp1:1∈Icc 1 k:=mem_Icc.2 ⟨le_rfl,hk⟩
  have hkk:k∈Icc 1 k:=mem_Icc.2 ⟨hk,le_rfl⟩
  have hp:k+1∈Icc 1 sched.g:=mem_Icc.2 ⟨by omega,by omega⟩
  have hp2:2≤k+1:=by omega
  have hpgt:¬k+1≤1:=by omega
  have hbk:=sched.hb_range (k+2) (mem_Icc.2 ⟨by omega,by omega⟩)
  have hchron:=chron k hk hk'
  let prev:=(pref.tbl k hkk).after valid hp_cut sched
  let gap:=sched.b_start (k+2)-sched.b_end (k+1)
  let s_gap:=replayOrd valid prev gap (by omega)
  have hGap : sched.b_end (k+1)+gap=sched.b_start (k+2):=by omega
  let before : Reach P (sched.b_start (k+1+1)) :=
    ⟨s_gap.val,by simpa only [hGap,show k+1+1=k+2 by omega] using s_gap.property⟩
  have hsub:prev.val⊆before.val:=replayOrd_mono valid prev gap (by omega)
  obtain ⟨M,hM,havail⟩:=hnext
  change ActualDth sched before.val M at hM
  change SizedSource sched (k+1) before.val M pref.G goal at havail
  have hMprev:pref.M≤M:=dth_largest_ge_of_card hM.2.1
    (pref.hM.trans (card_le_card (filter_subset_filter _ hsub)))
  have oldBefore : ∀ i∈Icc 1 k,SourceBeforeOK before.val (pref.G i) M := by
    intro i hi
    have H:=pref.sourceCurrent i hi
    exact ⟨H.1.trans hsub,fun z hz=>⟨(H.2 z hz).1,(H.2 z hz).2.trans hMprev⟩⟩
  obtain ⟨A,hsize,hApos,hAsz,hA,hdisj,hfull⟩:=havail
  have hdisj' : ∀ i∈Icc 1 k,Disjoint (pref.G i) A:=by simpa using hdisj
  let G:=Function.update pref.G (k+1) A
  have hG_old : ∀ i, i≤k→G i=pref.G i:=fun i hi=>by
    simp [G,show i≠k+1 by omega]
  have hG_new : G (k+1)=A:=by simp [G]
  have hG1 : G 1=pref.G 1:=hG_old 1 hk
  have hGc : (G (k+1)∪G 1).card≤n:=by
    apply prep_support_bound valid hp_cut sched hs hp before
    rw [hG_new,hG1]
    exact union_subset hA.1 (oldBefore 1 hp1).1
  obtain ⟨ptprev,hptprev⟩:=preparationTrace_rebase pref.trace
    (fun i _ hi=>(hG_old i hi).symm)
  have hprevLev : prepLevels sched.d k=(if k+1=2 then sched.d 1 else sched.d (k+1-1)+1):=by
    unfold prepLevels
    by_cases he:k=1
    · simp [he]
    · have hle:¬k≤1:=by omega
      have he2:k+1≠2:=by omega
      simp [hle,he2]
  simp only [Nat.add_sub_cancel] at hprevLev
  have hxprev : ∃ x : pref.r.out.A→ℕ,
      (∀ a,pref.r.out.x a=(x a:ℤ)) ∧
      ∀ a,x a∈before.val ∧ 0<x a ∧ x a≤M:=by
    choose x hx using pref.support
    exact ⟨x,fun a=>(hx a).1,fun a=>⟨hsub (hx a).2.1,(hx a).2.2.1,(hx a).2.2.2.trans hMprev⟩⟩
  obtain ⟨act,Mlaw,r,pt,pos,Rrows,hs_sub,hM_end,hr,hout,hpack,hsmall,hatom,hpair,hRnn,hRsum,hpos,hact,hdef,hrow⟩:=
    orig_run_prep_block_next_v4 (p:=k+1) valid hp_cut hn hs sched hp2 (by omega) G before
      (by rw [hG1]; exact (pref.sourceSize 1 hp1).1) (by rw [hG_new]; exact hApos)
      (by rw [hG1]; exact (pref.sourceSize 1 hp1).2.1) (by rw [hG_new]; exact hAsz.1)
      hGc (by rw [hG1]; exact (oldBefore 1 hp1).1) (by rw [hG_new]; exact hA.1)
      (by rw [hG1]; exact (oldBefore 1 hp1).2) (by rw [hG_new]; exact hA.2) hM.2.2
      pref.r (by simpa using ptprev)
      (by simp only [Nat.add_sub_cancel]; rw [←hprevLev]; exact pref.card)
      hxprev
      (by simp only [Nat.add_sub_cancel]; rw [←hprevLev]; exact pref.small)
      (by simp only [Nat.add_sub_cancel]; rw [←hprevLev]; exact pref.atom)
  let seg : OriginalSegment valid sched (k+1):={
    hp:=hp,before:=before,act:=act,pos:=pos,Rrows:=Rrows,
    hRnn:=by simpa [prepLevels,hpgt] using hRnn,
    hRsum:=by simpa [prepLevels,hpgt] using hRsum,
    hpos:=by simpa [prepLevels,hpgt,origK] using hpos,
    hact:=by simpa [prepLevels,hpgt] using hact,
    hdef:=by simpa [prepLevels,hpgt,origK,originalDeficient] using hdef}
  let tbl:=StageTable.extend valid sched pref.tbl seg
  have htbl_old:∀ i (hi:i∈Icc 1 k) (hi':i∈Icc 1 (k+1)),tbl i hi'=pref.tbl i hi:=
    fun i hi hi'=>StageTable.extend_old valid sched pref.tbl seg i hi hi'
  have htbl_new:∀ hi:k+1∈Icc 1 (k+1),tbl (k+1) hi=seg:=
    fun hi=>StageTable.extend_last valid sched pref.tbl seg hi
  have hMle:M≤2^(sched.d (k+1)+1)*M:=Nat.le_mul_of_pos_left M (Nat.one_le_pow _ _ (by omega))
  have hMpos:0<M:=hM.1
  have hkk':k+1∈Icc 1 (k+1):=mem_Icc.2 ⟨by omega,le_rfl⟩
  refine ⟨{
    hk:=by omega,hkg:=by omega,tbl:=tbl,
    coherent:=StageTable.extend_coherent valid hp_cut sched chron hk (by omega) pref.tbl seg pref.coherent rfl
    first_eq:=?_,G:=G,M:=2^(sched.d (k+1)+1)*M,Mpos:=by positivity,hM:=?_,
    sourceSize:=?_,sourceStart:=?_,sourceCurrent:=?_,disjoint:=?_,fullUnion:=?_,
    law:=Mlaw,r:=r,trace:=pt,card:=by simpa [prepLevels,hpgt,origK] using hr.2.1,
    support:=?_,small:=by simpa [prepLevels,hpgt,origK] using hsmall,
    atom:=by simpa [prepLevels,hpgt,origK] using hatom,
    pair:=by simpa [prepLevels,hpgt,origK] using hpair,rows:=?_},hG_old,(congrArg Finset.card hG_new).trans hsize⟩
  · rw [htbl_old 1 hp1]; exact pref.first_eq
  · rw [htbl_new]; exact hM_end
  · intro i hi
    by_cases he:i=k+1
    · subst i; rw [hG_new]; exact ⟨hApos,hAsz⟩
    · have hik:i≤k:=by have:=(mem_Icc.1 hi).2; omega
      rw [hG_old i hik]
      exact pref.sourceSize i (mem_Icc.2 ⟨(mem_Icc.1 hi).1,hik⟩)
  · intro i hi
    by_cases he:i=k+1
    · subst i; rw [htbl_new,hG_new]; exact ⟨M,hM,hA⟩
    · have hik:i≤k:=by have:=(mem_Icc.1 hi).2; omega
      have hio:i∈Icc 1 k:=mem_Icc.2 ⟨(mem_Icc.1 hi).1,hik⟩
      rw [htbl_old i hio hi,hG_old i hik]
      exact pref.sourceStart i hio
  · intro i hi
    rw [htbl_new]
    have H : SourceBeforeOK before.val (G i) M := by
      by_cases he:i=k+1
      · subst i; rwa [hG_new]
      · have hik:i≤k:=by have:=(mem_Icc.1 hi).2; omega
        rw [hG_old i hik]
        exact oldBefore i (mem_Icc.2 ⟨(mem_Icc.1 hi).1,hik⟩)
    exact ⟨H.1.trans hs_sub,fun z hz=>⟨(H.2 z hz).1,(H.2 z hz).2.trans hMle⟩⟩
  · intro i hi j hj hij
    change Disjoint (G i) (G j)
    by_cases hie:i=k+1
    · subst i
      have hjk:j≤k:=by have:=mem_Icc.1 hj; omega
      rw [hG_new,hG_old j hjk]
      exact (hdisj' j (mem_Icc.2 ⟨(mem_Icc.1 hj).1,hjk⟩)).symm
    · have hik:i≤k:=by have:=mem_Icc.1 hi; omega
      have hio:i∈Icc 1 k:=mem_Icc.2 ⟨(mem_Icc.1 hi).1,hik⟩
      by_cases hje:j=k+1
      · subst j; rw [hG_old i hik,hG_new]; exact hdisj' i hio
      · have hjk:j≤k:=by have:=mem_Icc.1 hj; omega
        rw [hG_old i hik,hG_old j hjk]
        exact pref.disjoint hio (mem_Icc.2 ⟨(mem_Icc.1 hj).1,hjk⟩) hij
  · intro he
    have hu:sourceUnionOne (k+1) G=sourceUnionOne k pref.G∪A:=by
      unfold sourceUnionOne indices
      rw [show Icc 1 (k+1)=insert (k+1) (Icc 1 k) by ext x; simp only [mem_Icc,mem_insert]; omega,
        biUnion_insert,hG_new,union_comm]
      congr 1
      exact biUnion_congr rfl (fun i hi=>hG_old i (mem_Icc.1 hi).2)
    rw [hu]
    simpa using hfull he
  · intro a
    obtain ⟨x,hx,hxp⟩:=hout
    rw [htbl_new]
    exact ⟨x a,hx a,hxp a⟩
  · intro h hh tr htr
    rcases hrow h hh tr htr with hold|hnew
    · have hhold:tr∈pref.trace.taggedRows h:=by
        rw [←hptprev h]; simpa using hold
      obtain ⟨hpold,hlevel,hdata⟩:=pref.rows h hh tr hhold
      have hple:=mem_Icc.1 hpold
      refine ⟨mem_Icc.2 ⟨hple.1,by omega⟩,hlevel,?_⟩
      unfold originalTagOK at hdata ⊢
      rw [StageTable.rows_extend_old valid sched pref.tbl seg hpold]
      exact hdata
    · obtain ⟨hprep,hlev1,hlev2,hrel,herr,heps⟩:=hnew
      refine ⟨by rw [hprep]; exact hkk',by rw [hprep]; simp [prepLevels,hpgt,hlev1,hlev2],hrel,herr,?_⟩
      have hrw : StageTable.rows valid sched tbl tr.prep tr.level=Rrows tr.level:=by
        rw [hprep]; exact StageTable.rows_extend_last valid sched pref.tbl seg tr.level
      rw [hrw]
      simpa [hprep,origK] using heps


/-- Given the actual schedule and feasible integer counts, the sources
can be chosen during the execution. The conclusion includes the original
five estimates for the same law, without a source-policy hypothesis. -/
theorem rolling_with_quotas_100 (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    (first:Reach P (sched.b_start 2)) (q:ℕ→ℕ) (plan:QuotaPlan sched q) :
    ∃ pref:AdaptivePrefix valid hp_cut sched chron first sched.g,
      (∀ i ∈ Icc 1 sched.g, (pref.G i).card = q i) ∧
      OriginalOneConclusions valid hp_cut sched chron first pref := by
  have allSteps : ∀ k, 1 ≤ k → k ≤ sched.g →
      ∃ pref:AdaptivePrefix valid hp_cut sched chron first k,
        ∀ i ∈ Icc 1 k, (pref.G i).card = q i := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hkg
      by_cases start:k=0
      · subst k
        have h0 : (spent (fun _=>∅) 0).card=SourceCapacity.total q 0 := by
          simp [spent,SourceCapacity.total]
        have choice := quota_choice valid hp_cut sched q plan 0 hkg first (fun _=>∅) h0
        obtain ⟨pref,size⟩ := first_with_size valid hp_cut sched hn hs chron first (q 1) choice
        refine ⟨pref,?_⟩
        intro i hi
        have eq:i=1:=by have:=mem_Icc.mp hi;omega
        rwa [eq]
      have hkpos : 1≤k := by omega
      obtain ⟨pref,sizes⟩ := ih hkpos (by omega)
      have past := SourceCapacity.counted sizes pref.disjoint
      have choice := quota_choice valid hp_cut sched q plan k hkg
        (nextBefore valid hp_cut sched chron first hkg pref) pref.G past
      obtain ⟨extended,unchanged,size⟩ :=
        next_with_size valid hp_cut sched hn hs chron first hkg pref (q (k+1)) choice
      refine ⟨extended,?_⟩
      intro i hi
      obtain ⟨lo,ub⟩ := mem_Icc.mp hi
      by_cases final:i=k+1
      · rwa [final]
      have le:i≤k:=by omega
      rw [unchanged i le]
      exact sizes i (mem_Icc.mpr ⟨lo,le⟩)
  obtain ⟨pref,sizes⟩ := allSteps sched.g sched.hg_ge le_rfl
  exact ⟨pref,sizes,adaptive_end valid hp_cut sched chron first hn hs pref⟩

theorem original_success_of_quotas (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    (first:Reach P (sched.b_start 2)) (q:ℕ→ℕ) (plan:QuotaPlan sched q) :
    OriginalSuccess valid hp_cut sched chron first := by
  obtain ⟨pref,_,h⟩ := rolling_with_quotas_100 valid hp_cut sched hn hs chron first q plan
  exact ⟨pref,h⟩


/-- One feasible example of supply suffices. Its pivot sets need not
be the random sets reached by the actual preparation, and it supplies
no choices on any other branch. The conclusion preserves all source
sizes while selecting the elements along the actual executed trace.
The sample index starts at zero, the actual prefix table starts at one. -/
theorem rolling_from_one_example_100 (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    (first:Reach P (sched.b_start 2))
    (S G : ℕ → Finset ℕ) (M : ℕ → ℕ)
    (nested : ∀ i j, i<j → j<sched.g → S i ⊆ S j)
    (zero : ∀ i<sched.g, 0 ∈ S i)
    (atStart : ∀ i<sched.g, (S i).card ≤ sched.b_start (i+2)+2)
    (rank : ∀ i<sched.g, SourceCapacity.Threshold sched.D (S i) (M i))
    (eligible : ∀ i<sched.g, G i ⊆ SourceCapacity.usable (S i) (M i))
    (disjoint : ∀ i<sched.g, Disjoint (SourceCapacity.used G i) (G i))
    (sizes : ∀ i<sched.g, 0 < (G i).card ∧ SourceSizeOK sched (i+1) (G i))
    (mass : (n:ℝ)/2 ≤ ((SourceCapacity.used G sched.g).card : ℝ)) :
    ∃ pref:AdaptivePrefix valid hp_cut sched chron first sched.g,
      (∀ i < sched.g, (pref.G (i+1)).card = (G i).card) ∧
      OriginalOneConclusions valid hp_cut sched chron first pref := by
  let q := fun i : ℕ => (G (i-1)).card
  have pref : SourceCapacity.Prefix S M (fun i => q (i+1)) G sched.g := by
    intro i hi
    exact ⟨by simp [q],eligible i hi,disjoint i hi⟩
  obtain ⟨room,eq⟩ := SourceCapacity.counts_of_example q nested zero rank pref
  have plan : QuotaPlan sched q := by
    refine ⟨?_,fun k hk => (room k hk).trans (atStart k hk),?_⟩
    · intro i hi
      obtain ⟨lo,up⟩ := mem_Icc.mp hi
      have size := sizes (i-1) (by omega)
      rw [Nat.sub_add_cancel lo] at size
      exact size
    · rwa [←eq]
  obtain ⟨actual,size,laws⟩ := rolling_with_quotas_100 valid hp_cut sched hn hs chron first q plan
  refine ⟨actual,?_,laws⟩
  intro i hi
  rw [size (i+1) (mem_Icc.mpr ⟨by omega,hi⟩)]
  simp [q]

#print axioms rolling_from_one_example_100

#print axioms quota_choice
#print axioms rolling_with_quotas_100
#print axioms original_success_of_quotas
end
end MultiplicationBudget.RollingFourier.Printed100
