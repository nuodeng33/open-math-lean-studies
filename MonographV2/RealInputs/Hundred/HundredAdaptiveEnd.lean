module
public import HundredAdaptiveNext
@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags WeightedSinc DiscreteFourier
noncomputable section
variable {K:Type} [Field K] [CharZero K]
variable {P:Route K} {n bound p_cut:ℕ} {s_real:ℝ}
variable (valid:P.Valid bound n) (hp_cut:p_cut≤n)
variable (sched:OriginalPrepSchedule P n p_cut s_real)
variable (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
variable (first:Reach P (sched.b_start 2))
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem adaptive_all (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (policy:OriginalSourcePolicy sched) (hfirst:∃ M,ActualDth sched first.val M) :
    Nonempty (AdaptivePrefix valid hp_cut sched chron first sched.g) := by
  have hgen : ∀ k,1≤k→k≤sched.g→Nonempty (AdaptivePrefix valid hp_cut sched chron first k) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk hkg
      by_cases he:k=0
      · subst k; exact adaptive_first valid hp_cut sched hn hs chron first policy hfirst
      · obtain ⟨pr⟩:=ih (by omega) (by omega)
        exact adaptive_next valid hp_cut sched hn hs chron first policy (by omega) pr
  exact hgen sched.g sched.hg_ge le_rfl

/-- Actual normalized sum of all ordinary losses inside executed preparations.
Ordinary gates in the gaps may also be included in R, as permitted in the
original lemma (they have nonnegative unused amount). -/
def prefixOrdinaryR (pref:AdaptivePrefix valid hp_cut sched chron first sched.g) : ℝ :=
    (∑ p∈Icc 1 sched.g,StageTable.loss valid sched pref.tbl p)/(origK (n:=n))^2

/-- All five original quantitative conclusions on the SAME sequential
adaptive trace. No surrogate deficit or terminal target used. -/
def OriginalOneConclusions (pref:AdaptivePrefix valid hp_cut sched chron first sched.g) : Prop :=
    let K:=origK (n:=n)
    let R:=prefixOrdinaryR valid hp_cut sched chron first pref
    let η:=canonCExp*(1/(Real.log (sched.L sched.g)/Real.log 2)^3+
      (Real.log (sched.L sched.g)/Real.log 2)/sched.L sched.g+
      sched.L 1*(Real.log (sched.L 1)/Real.log 2)*(n:ℝ)^(-1/10:ℝ))
    let G:=pref.G
    let pos:=StageTable.pos valid sched pref.tbl
    let r:=pref.r
    (∀ a:ℤ,OriginalOuter.atom (sampleWeight r.out.w (2^16)) (samples r.out.x (2^16)) a ≤
        (2:ℝ)^(η*(R+1))*((2:ℝ)^62*(logTwo n/(sourceUnionOne sched.g G).card)*
        (2:ℝ)^(-target (sourceUnionOne sched.g G) (logTwo n))+(n:ℝ)^(-8:ℝ))) ∧
    (∀ U:Finset ℤ,(U.card:ℝ)≤128*K→setMass r.out.w r.out.x U≤(1:ℝ)/1000) ∧
    (∀ z:ℤ,OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z≤1/(K*(sched.L sched.g)^(9/10:ℝ))) ∧
    samplingCharge (actualSampling sched.g sched.d pos) (fun u=>(P.loss ⊤ u:ℝ)) K ≤
      absCJ*(1+(originalDefScale sched.g sched.L (originalDeficient sched))^(1/20:ℝ)) ∧
    ∀ p∈Icc 1 sched.g,(((Icc 1 (prepLevels sched.d p)).biUnion (pos p)).card:ℝ)≤644*K*(sched.L p)^(1/20:ℝ)

theorem adaptive_end (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (pref:AdaptivePrefix valid hp_cut sched chron first sched.g) :
    OriginalOneConclusions valid hp_cut sched chron first pref := by
  classical
  let K:=origK (n:=n)
  have hK:1≤K:=K_real_ge_one_of_N0 hn
  have hKpos:0<K:=by linarith
  have hn10000 := N₀_sched_ge_pow10000.trans hn
  have hn256:(256:ℝ)≤n:= (by norm_num : (256:ℝ)≤2^8).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 8≤10000)).trans hn10000)
  have ht_pos:0<logTwo (n:ℝ):=by
    unfold logTwo
    exact div_pos (Real.log_pos (by linarith only [hn256])) (Real.log_pos (by norm_num))
  have ht_le:logTwo (n:ℝ)≤n:= (one_le_div ht_pos).1 hK
  have hLbig : ∀ p∈Icc 1 sched.g,(2:ℝ)^(2^22:ℕ)≤sched.L p:=by
    intro p hp
    apply (Real.log_le_log_iff (by positivity) (orig_sched_L_pos sched hs p hp)).1
    rw [Real.log_pow]
    have h := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).1 (sched.hL_log p hp)
    norm_num at h ⊢
    exact h
  let R:=prefixOrdinaryR valid hp_cut sched chron first pref
  let Rall:=StageTable.rows valid sched pref.tbl
  let pos:=StageTable.pos valid sched pref.tbl
  have hpos:∀ p∈Icc 1 sched.g,∀ j∈Icc 1 (prepLevels sched.d p),(pos p j).card≤poolSize K (sched.L p) j:=by
    intro p hp j hj
    simpa [pos,StageTable.pos,hp,K] using ((pref.tbl p hp).hpos j hj).1.le
  have hRnn:∀ p∈Icc 1 sched.g,∀ j∈Icc 1 (prepLevels sched.d p),0≤Rall p j:=by
    intro p hp j hj
    simpa [Rall,StageTable.rows,hp] using (pref.tbl p hp).hRnn j hj
  have hRtot:0≤R:=by
    unfold R prefixOrdinaryR
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro p hp
    simpa [StageTable.loss,hp] using (pref.tbl p hp).ordinaryLoss_nn valid sched
  have hRbound:(∑ p∈Icc 1 sched.g,∑ j∈Icc 1 (prepLevels sched.d p),Rall p j)≤
      ∑ p∈Icc 1 sched.g,StageTable.loss valid sched pref.tbl p:=by
    apply sum_le_sum
    intro p hp
    simpa [Rall,StageTable.rows,StageTable.loss,hp,OriginalSegment.ordinaryLoss] using (pref.tbl p hp).hRsum
  let ts:=pref.trace.taggedRows (2^15)
  let Rrow:=fun (i:Fin ts.length)=>Rall ts[i.val].prep ts[i.val].level
  have hRsum:(∑ i,Rrow i)/K^2≤R:=
    div_le_div_of_nonneg_right ((taggedRows_sum_R_le pref.trace (2^15) Rall hRnn).trans hRbound) (by positivity)
  have hnear : ∀ p∈Icc 1 sched.g,¬originalDeficient sched p→∀ j∈Icc 1 (prepLevels sched.d p),∀ u∈pos p j,
      2-thetaLevel K (sched.L p) (canonWold K sched.L sched.d p j) j≤(P.loss ⊤ u:ℝ)/K:=by
    intro p hp hnd j hj u hu
    have hgood := ((pref.tbl p hp).hdef).resolve_right hnd j hj u
      (by simpa [pos,StageTable.pos,hp] using hu)
    apply (le_div_iff₀ hKpos).2
    linarith only [hgood]
  have hmain := same_trace_original_one pref.r pref.trace sched.L (n:ℝ) K R sched.D
    (originalDeficient sched) pos (fun u=>(P.loss ⊤ u:ℝ)) sched.hg_ge hn256 hK rfl sched.hD_eq
    ((sched.hL_ub 1 (mem_Icc.2 ⟨le_rfl,sched.hg_ge⟩)).trans ht_le) hLbig sched.hscale
    sched.hd_eq pref.disjoint (pref.fullUnion rfl)
    (fun z hz=>by obtain ⟨i,hi,hz⟩:=mem_biUnion.1 hz; exact ((pref.sourceCurrent i hi).2 z hz).1)
    (fun i hi=>(pref.sourceSize i hi).2)
    (fun i hi=>(pref.sourceSize i hi).1)
    Rrow hRtot
    (fun i=>by
      have H:=pref.rows (2^15) (by norm_num) ts[i.val] (List.getElem_mem i.isLt)
      exact hRnn _ H.1 _ H.2.1)
    hRsum
    (fun i=>by
      have H:=pref.rows (2^15) (by norm_num) ts[i.val] (List.getElem_mem i.isLt)
      exact H.2.2.2.2)
    (fun tr htr=>(pref.rows (2^15) (by norm_num) tr htr).2.2.1)
    (fun tr htr=>(pref.rows (2^15) (by norm_num) tr htr).2.2.2.1)
    pref.small pref.pair hpos (fun _=>Nat.cast_nonneg _) hnear
  exact hmain

/-- Genuine successive-preparation result for the original adaptive-source
input, with the weak schedule independently constructed from available
capacity by original_prep_schedule_exists. -/
theorem original_rolling_adaptive_one (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (policy:OriginalSourcePolicy sched) (hfirst:∃ M,ActualDth sched first.val M) :
    ∃ pref:AdaptivePrefix valid hp_cut sched chron first sched.g,
      OriginalOneConclusions valid hp_cut sched chron first pref := by
  obtain ⟨pref⟩:=adaptive_all valid hp_cut sched chron first hn hs policy hfirst
  exact ⟨pref,adaptive_end valid hp_cut sched chron first hn hs pref⟩

#print axioms adaptive_all
#print axioms original_rolling_adaptive_one
end
end MultiplicationBudget.RollingFourier.Printed100
