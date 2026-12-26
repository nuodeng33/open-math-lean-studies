module
public import FinalOriginalRates
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter OriginalIndex ActivationBudget
noncomputable section
/-- Original Z: max deficient scale over the actual windows, exactly one when
there are no deficient preparations. No surrogate asymptotic s is included. -/
def originalDefScale (g : ℕ) (L : ℕ  →  ℝ) (D : ℕ  →  Prop) : ℝ := by
  classical
  let ps := (Icc 1 g).filter D
  exact if h : ps.Nonempty then ps.sup' h L else 1
theorem originalDefScale_none (g : ℕ) (L : ℕ  →  ℝ) (D : ℕ  →  Prop)
    (h : ∀ p ∈ Icc 1 g, ¬D p) : originalDefScale g L D = 1 := by
  classical
  unfold originalDefScale
  dsimp only
  split_ifs with hne
  · obtain ⟨p,hp⟩:=hne
    exact False.elim ((h p (mem_filter.1 hp).1) (mem_filter.1 hp).2)
  · rfl
theorem originalDefScale_ge (g : ℕ) (L : ℕ  →  ℝ) (D : ℕ  →  Prop)
    {p : ℕ} (hp : p ∈ Icc 1 g) (hD : D p) : L p  ≤  originalDefScale g L D := by
  classical
  unfold originalDefScale
  dsimp only
  have hmem : p ∈ (Icc 1 g).filter D := mem_filter.2 ⟨hp,hD⟩
  split_ifs with hne
  · exact Finset.le_sup' L hmem
  · exact False.elim (hne ⟨p,hmem⟩)
theorem originalDefScale_ge_one (g : ℕ) (L : ℕ  →  ℝ) (D : ℕ  →  Prop)
    (hL : ∀ p ∈ Icc 1 g, 1  ≤  L p) : 1  ≤  originalDefScale g L D := by
  classical
  unfold originalDefScale
  dsimp only
  split_ifs with hne
  · obtain ⟨p,hp⟩ := hne
    exact (hL _ (mem_filter.1 hp).1).trans (Finset.le_sup' L hp)
  · exact le_rfl
theorem originalDefScale_attained (g : ℕ) (L : ℕ  →  ℝ) (D : ℕ  →  Prop)
    (h : ∃ p ∈ Icc 1 g, D p) :
    ∃ p ∈ Icc 1 g, D p ∧ originalDefScale g L D = L p := by
  classical
  obtain ⟨p,hp,hD⟩:=h
  have hne : ((Icc 1 g).filter D).Nonempty := ⟨p,mem_filter.2 ⟨hp,hD⟩⟩
  unfold originalDefScale
  dsimp only
  rw [dite_eq_left hne]
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup' hne L
  exact ⟨q,(mem_filter.1 hq).1,(mem_filter.1 hq).2,he⟩

private theorem sum_biUnion_original {α β : Type} [DecidableEq β] (I : Finset α)
    (S : α  →  Finset β) (f : β  →  ℝ) (hf : ∀ i, 0  ≤  f i) :
    ∑ i ∈ I.biUnion S, f i  ≤  ∑ a ∈ I, ∑ i ∈ S a, f i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have he := Finset.sum_union_inter (s₁:=S a) (s₂:=s.biUnion S) (f:=f)
    have hn : 0  ≤  ∑ i ∈ S a ∩ s.biUnion S, f i := sum_nonneg (fun i _=>hf i)
    linarith
/-- Exact actual sampling set bound, independent of global terminal proof. -/
theorem actual_charge_original_Z (K : ℝ) (g : ℕ) (L : ℕ  →  ℝ) (d : ℕ  →  ℕ)
    (D : ℕ  →  Prop) (S : ℕ  →  ℕ  →  Finset ℕ) (c : ℕ  →  ℝ)
    (hK : 1  ≤  K)
    (hbase : ∀ p ∈ Icc 1 g, 2  ≤  L p)
    (hstep : ∀ p, 1  ≤  p  →  p < g  →  (3/2:ℝ)*L (p+1)  ≤  L p)
    (hd : ∀ p ∈ Icc 1 g, (d p:ℝ)  ≤  3*(Real.log (L p)/Real.log 2))
    (hWold_ge : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 2 (d p+1),
      (poolSize K (L p) (j-1):ℝ)/2  ≤  canonWold K L d p j)
    (hS : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p+1), (S p j).card  ≤  poolSize K (L p) j)
    (hc : ∀ i, 0  ≤  c i)
    (hnear : ∀ p ∈ Icc 1 g, ¬D p  →  ∀ j ∈ Icc 1 (d p+1), ∀ i ∈ S p j,
      2-thetaLevel K (L p) (canonWold K L d p j) j  ≤  c i / K) :
    samplingCharge ((Icc 1 g).biUnion (fun p=>(Icc 1 (d p+1)).biUnion (S p))) c K  ≤ 
      absCJ * (1+(originalDefScale g L D) ^ (1/20:ℝ)) := by
  classical
  let Z:=originalDefScale g L D
  have hZ : 1  ≤  Z := originalDefScale_ge_one g L D (fun p hp=>by linarith [hbase p hp])
  have hJ := actual_total_sampling_charge_bound_abs K Z g L d (canonWold K L d) S (fun _ _ i=>c i)
    hK hZ hbase hstep hd (fun _ _=>by simp [canonWold]) hWold_ge hS (fun _ _ _ _ i _=>hc i)
    (fun p hp hz => hnear p hp (fun hD=>hz.not_ge (originalDefScale_ge g L D hp hD)))
  apply le_trans _ hJ
  unfold samplingCharge
  let f:=fun i=>max (2-c i/K) 0/K
  have hf : ∀ i,0 ≤ f i:=fun _=>div_nonneg (le_max_right _ _) (by linarith)
  exact (sum_biUnion_original _ _ _ hf).trans (sum_le_sum (fun p _=>sum_biUnion_original _ _ _ hf))

/-- The predecessor-pool lower bound in all actual levels follows from the
canonical depth and scales; no separate merge numerical premise. -/
theorem canonWold_ge_half (K : ℝ) (g : ℕ) (L : ℕ  →  ℝ) (d : ℕ  →  ℕ)
    (hK : 1  ≤  K)
    (hL : ∀ p ∈ Icc 1 g, (2:ℝ)^(2^22:ℕ)  ≤  L p)
    (hstep : ∀ p,1  ≤  p  →  p < g  →  (3/2:ℝ)*L (p+1)  ≤  L p)
    (hd : ∀ p ∈ Icc 1 g, d p=canonD (L p)) :
    ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 2 (d p+1),
      (poolSize K (L p) (j-1):ℝ)/2  ≤  canonWold K L d p j := by
  intro p hp j hj
  have hL100 : ∀ i ∈ Icc 1 g, (2:ℝ)^100 ≤ L i := fun i hi=>
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)  ≤  2) (by decide : 100 ≤ 2^22)).trans (hL i hi)
  have hLpos : ∀ i ∈ Icc 1 g, 0<L i := fun i hi=>
    (by positivity : (0:ℝ)<(2:ℝ)^100).trans_le (hL100 i hi)
  unfold canonWold
  have hj_not1 : ¬ j ≤ 1:=by have:=(mem_Icc.1 hj).1; omega
  simp only [hj_not1,↓reduceIte]
  by_cases hjd:j ≤ d p
  · simp only [hjd,↓reduceIte]
    nlinarith [Nat.cast_nonneg (α:=ℝ) (poolSize K (L p) (j-1))]
  · simp only [hjd,↓reduceIte]
    have hjeq:j-1=d p:=by have:=(mem_Icc.1 hj).2; omega
    rw [hjeq]
    by_cases hp1:p ≤ 1
    · have hpeq:p=1:=by have:=(mem_Icc.1 hp).1; omega
      subst p
      simp only [le_rfl,↓reduceIte]
      nlinarith [Nat.cast_nonneg (α:=ℝ) (poolSize K (L 1) (d 1))]
    · simp only [hp1,↓reduceIte]
      apply le_min
      · nlinarith [Nat.cast_nonneg (α:=ℝ) (poolSize K (L p) (d p))]
      · have hp_prev:p-1∈Icc 1 g:=mem_Icc.2 ⟨by omega,by have:=(mem_Icc.1 hp).2; omega⟩
        have hL_le:L p ≤ L (p-1):=by
          have h:=hstep (p-1) (by omega) (by have:=(mem_Icc.1 hp).2; omega)
          rw [show p-1+1=p by omega] at h
          linarith [hLpos p hp]
        let j_prev:=if p=2 then d 1 else d (p-1)+1
        have hjprev_pos:1 ≤ j_prev:=by
          unfold j_prev
          split_ifs with h2
          · subst p
            have hp':(1:ℕ)∈Icc 1 g:=by simpa using hp_prev
            rw [hd _ hp']
            exact (canonD_specs _ (hL100 _ hp')).1
          · omega
        have hjprev_le:j_prev ≤ d (p-1)+1:=by
          unfold j_prev
          split_ifs with h2
          · subst p; norm_num
          · exact le_rfl
        have hprev_log : (j_prev:ℝ)  ≤  3*(Real.log (L (p-1))/Real.log 2) := by
          rw [hd _ hp_prev] at hjprev_le
          exact (Nat.cast_le.mpr hjprev_le).trans (canonD_merge_log _ (hL100 _ hp_prev))
        have hbase_prev:2 ≤ L (p-1)^(1/(32*Real.sqrt (j_prev:ℝ))):=
          (by norm_num : (2:ℝ) ≤ 2^28).trans (asymp_L_pool _ _ (hL _ hp_prev) hjprev_pos hprev_log)
        have hp_specs:=canonD_specs _ (hL100 _ hp)
        have hp_prev_specs:=canonD_specs _ (hL100 _ hp_prev)
        rw [←hd _ hp] at hp_specs
        rw [←hd _ hp_prev] at hp_prev_specs
        exact poolSize_merge_cushion K (L p) (L (p-1)) (d p) (d (p-1)) j_prev hK
          ((by norm_num : (2:ℝ)^20 ≤ 2^100).trans (hL100 _ hp)) hL_le hp_specs.2.1
          hp_prev_specs.2.2.1 hjprev_pos hjprev_le hbase_prev
#print axioms actual_charge_original_Z
#print axioms canonWold_ge_half
end
end MultiplicationBudget.RollingFourier
