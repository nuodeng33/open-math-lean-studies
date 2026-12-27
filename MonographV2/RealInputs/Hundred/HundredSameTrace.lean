import HundredQuotaRolling

/-! Chapter 5, original availability assumptions. The window endpoints
and the distribution are obtained from the same execution. -/
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags
noncomputable section
variable {K : Type} [Field K] [CharZero K]
variable {P : Route K} {n bound p_cut : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem allowed_iff {W : Finset ℕ} {κ θ : ℝ} {u : ℕ} :
    allowed P W κ θ u ↔
      u ∈ useWindow (fun i => (P.loss ⊤ i : ℝ)) κ θ W := by
  classical
  let c := fun i => (P.loss ⊤ i : ℝ)
  have eq : CostWindows.candidates W c κ θ = qualifies c κ θ W := by
    ext x
    simp only [CostWindows.candidates,CostWindows.target,qualifies,mem_filter,Set.mem_Ioo]
  have short : isDeficient P W κ θ ↔ shortfall c κ θ W := by
    change ((CostWindows.candidates W c κ θ).card : ℝ) < θ * W.card / 8 ↔
      ((qualifies c κ θ W).card : ℝ) < θ * W.card / 8
    rw [eq]
  change u ∈ W ∧ (isDeficient P W κ θ ∨ u ∈ CostWindows.candidates W c κ θ) ↔
    u ∈ useWindow c κ θ W
  rw [short,eq,useWindow]
  split
  · rename_i h
    exact ⟨fun a => a.1,fun hu => ⟨hu,Or.inl h⟩⟩
  rename_i h
  exact ⟨fun a => a.2.resolve_left h,fun hu => ⟨filter_subset _ _ hu,Or.inr hu⟩⟩

/-- No schedule or supply policy is among the hypotheses. The count
inequalities guard each prefix and the original total source size. -/
theorem same_trace_100
    (valid:P.Valid bound n) (hp_cut:p_cut≤n)
    (hn:N₀_sched≤(n:ℝ)) (g:ℕ) (hg:1≤g)
    (L:ℕ→ℝ) (hL_g:(2:ℝ)^(2^22:ℕ)≤L g) (hL_1:L 1≤logTwo n)
    (hscale:∀ p,1≤p→p<g→(3/2:ℝ)*L (p+1)≤L p)
    (b_start b_end:ℕ→ℕ)
    (hb_range:∀ p∈Icc 1 (g+1), b_start p<b_end p ∧ b_end p≤p_cut)
    (chron:∀ p,1≤p→p<g→b_end (p+1)≤b_start (p+2))
    (hcapacity:∀ p∈Icc 1 g,L p*((n:ℝ)/logTwo n)/4≤
       ((availGates P ((n:ℝ)/logTwo n) (b_start (p+1)) (b_end (p+1))).card:ℝ))
    (first:Reach P (b_start 2)) (q:ℕ→ℕ)
    (sizes:∀ p∈Icc 1 g, 0<q p ∧ L p*((n:ℝ)/logTwo n)/2 ≤ (q p:ℝ) ∧
      (q p:ℝ) ≤ 2*L p*((n:ℝ)/logTwo n))
    (room:∀ k<g, SourceCapacity.total q (k+1) + (⌈128*((n:ℝ)/logTwo n)⌉₊+1) ≤
      b_start (k+2)+2)
    (mass:(n:ℝ)/2 ≤ (SourceCapacity.total q g:ℝ)) :
    ∃ (sched:OriginalPrepSchedule P n p_cut (128*L g)),
      sched.g=g ∧ sched.L=L ∧ sched.b_start=b_start ∧ sched.b_end=b_end ∧
      ∃ (chron':∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
        (first':Reach P (sched.b_start 2))
        (pref:AdaptivePrefix valid hp_cut sched chron' first' sched.g),
        first'.val=first.val ∧
        (∀ i ∈ Icc 1 sched.g, (pref.G i).card=q i) ∧
        OriginalOneConclusions valid hp_cut sched chron' first' pref ∧
        ∀ (p:ℕ) (hp:p∈Icc 1 sched.g), ∀ j∈Icc 1 (prepLevels sched.d p),
          let κ := (n:ℝ)/logTwo n
          let W := availGates P κ (sched.w_start p (j-1)) (sched.w_end p (j-1))
          let θ := thetaLevel κ (sched.L p) (canonWold κ sched.L sched.d p j) j
          W.card = windowSize (sched.L p) κ j ∧
          ((pref.tbl p hp).pos j).card = poolSize κ (sched.L p) j ∧
          (pref.tbl p hp).pos j ⊆ useWindow (fun i => (P.loss ⊤ i:ℝ)) κ θ W := by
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
  have plan : QuotaPlan sched q := by
    unfold QuotaPlan
    rw [sched.hD_eq,hg',hL',hstart]
    exact ⟨sizes,room,mass⟩
  obtain ⟨pref,cards,all⟩ :=
    rolling_with_quotas_100 valid hp_cut sched hn (by positivity) chron' first' q plan
  refine ⟨sched,hg',hL',hstart,hend,chron',first',pref,rfl,cards,all,?_⟩
  intro p hp j hj κ W θ
  have rule := (pref.tbl p hp).hpos j hj
  refine ⟨?_,rule.1,fun _ hu => allowed_iff.mp (rule.2 _ hu)⟩
  have lo := (mem_Icc.mp hj).1
  have hi := (mem_Icc.mp hj).2
  have w := sched.hw_card p hp (j-1) (by omega)
  rw [Nat.sub_add_cancel lo] at w
  exact w

#print axioms allowed_iff
#print axioms same_trace_100
end
end MultiplicationBudget.RollingFourier.Printed100
