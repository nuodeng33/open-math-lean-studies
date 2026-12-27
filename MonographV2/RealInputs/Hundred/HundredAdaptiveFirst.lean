module
public import HundredAdaptivePrefix
@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags
noncomputable section
variable {K:Type} [Field K] [CharZero K]
variable {P:Route K} {n bound p_cut:ℕ} {s_real:ℝ}
variable (valid:P.Valid bound n) (hp_cut:p_cut≤n)
variable (sched:OriginalPrepSchedule P n p_cut s_real)

theorem adaptive_first (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    (first:Reach P (sched.b_start 2)) (policy:OriginalSourcePolicy sched)
    (hfirst:∃ M,ActualDth sched first.val M) :
    Nonempty (AdaptivePrefix valid hp_cut sched chron first 1) := by
  classical
  have hp1 : 1∈Icc 1 sched.g:=mem_Icc.2 ⟨le_rfl,sched.hg_ge⟩
  obtain ⟨M,hM⟩:=hfirst
  obtain ⟨A,hApos,hAsz,hA,hdisj,hfull⟩:=policy 1 hp1 first M (fun _=>∅) hM
     (fun i hi=>by simp at hi) (by simp)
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
    rows:=?_ }⟩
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
#print axioms adaptive_first
end
end MultiplicationBudget.RollingFourier.Printed100
