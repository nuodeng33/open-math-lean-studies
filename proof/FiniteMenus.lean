module
public import CommonMenu
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real Set
open scoped Classical
noncomputable section
variable {s : ℕ}
def opposite (τ : Word s) : Word s := fun i=>!τ i
theorem opposite_sum (w : Fin s→ℝ) (σ τ : Word s) :
    disagreement w σ τ+disagreement w σ (opposite τ)=∑i,w i := by
  simp only [disagreement,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  cases h₁:σ i <;> cases h₂:τ i <;> simp [opposite,h₂]
theorem opposite_pair_loss (hs : 2≤s) (τ : Word s) :
    sSup (cubeValues {τ,opposite τ} (insert_nonempty _ _))=1/2 := by
  let T:Finset (Word s):={τ,opposite τ}
  have ht : T.Nonempty:=insert_nonempty _ _
  change sSup (cubeValues T ht)=_
  apply le_antisymm
  · rw [exists_good_word_iff (by omega)]
    intro σ w _ hsum
    have h:=opposite_sum w σ τ
    rw [hsum] at h
    by_cases hh : disagreement w σ τ ≤ 1/2
    · exact ⟨τ,mem_insert_self ..,hh⟩
    · exact ⟨opposite τ,by simp [T],by linarith⟩
  · let a:Fin s:=⟨0,by omega⟩
    let b:Fin s:=⟨1,by omega⟩
    have hab : a ≠ b := by intro h;have := congrArg Fin.val h;change 0=1 at this;omega
    let w (i:Fin s) : ℝ := (if i=a then 1/2 else 0)+(if i=b then 1/2 else 0)
    let σ : Word s:=fun i=>if i=b then !(τ i) else τ i
    have hsum : ∑i,w i=1 := by simp [w,Finset.sum_add_distrib];norm_num
    have hm : disagreement w σ τ=1/2 := by
      have e (i:Fin s) : (if σ i=τ i then 0 else w i) = (if i=b then 1/2 else 0) := by
        by_cases hi : i=b
        · subst i;cases h:τ b <;> simp [σ,w,h,Ne.symm hab]
        · simp [σ,hi]
      simp [disagreement,e]
    have h2:=opposite_sum w σ τ
    rw [hsum,hm] at h2
    have hmem : T.inf' ht (disagreement w σ) ∈ cubeValues T ht :=
      ⟨σ,w,fun i=>by dsimp [w];split <;> split <;> norm_num,hsum,rfl⟩
    apply le_trans _ (le_csSup (cubeValues_bdd _ _) hmem)
    apply le_inf'; intro t ht'
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht'
    rcases ht' with rfl|rfl <;> linarith

theorem square_strict_forces_all (T : Finset (Word 2)) (ht:T.Nonempty)
    (h : sSup (cubeValues T ht)<1/2) : T=Finset.univ := by
  apply zero_radius_forces_univ (by decide) ht le_rfl
  apply Nat.floor_eq_zero.mpr
  norm_num at *
  linarith

def supportScores (T : Finset (Word s)) (ht:T.Nonempty) : Set ℝ :=
  (fun z => T.sup' ht (cutValue z)) '' {z : Fin s→ℝ | ∑i,|z i|=1}

theorem signed_support_minimum (hs : 0<s) (T : Finset (Word s)) (ht:T.Nonempty) :
    IsLeast (supportScores T ht) (1-2*sSup (cubeValues T ht)) := by
  let S : Set (Fin s→ℝ):={z | ∑i,|z i|=1}
  let f (z:Fin s→ℝ):=T.sup' ht (cutValue z)
  have hS : IsCompact S := by
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc (a:=fun _ : Fin s => (-1:ℝ)) (b:=fun _ : Fin s=>(1:ℝ)))
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const
    · intro z hz
      have hh (i : Fin s) : |z i| ≤ 1 := by
        have e:= Finset.single_le_sum (s:=univ) (f:=fun i=>|z i|) (fun i _=>abs_nonneg _) (mem_univ i)
        exact e.trans_eq hz
      exact ⟨fun i=>(abs_le.mp (hh i)).1,fun i=>(abs_le.mp (hh i)).2⟩
  have hne : S.Nonempty := by
    refine ⟨Pi.single (⟨0,hs⟩ : Fin s) 1,?_⟩
    change ∑i, |(Pi.single (⟨0,hs⟩ : Fin s) (1:ℝ) : Fin s→ℝ) i|=1
    simp [Pi.single_apply,apply_ite abs]
  have hf : Continuous f := by
    apply Continuous.finset_sup'_apply
    intro τ _
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  obtain ⟨z,hz,hm⟩:= hS.exists_isMinOn hne hf.continuousOn
  have low : 1-2*sSup (cubeValues T ht)≤f z := by
    obtain ⟨τ,hτ,hh⟩:=(support_criterion hs T ht _).mp le_rfl z hz
    exact hh.trans (le_sup' (f:=cutValue z) hτ)
  have hi : sSup (cubeValues T ht) ≤ (1-f z)/2 := by
    apply (support_criterion hs T ht _).mpr
    intro y hy
    obtain ⟨τ,hτ,hmax⟩:= exists_mem_eq_sup' ht (cutValue y)
    refine ⟨τ,hτ,?_⟩
    have hzy : f z ≤ f y := hm hy
    change f y = cutValue y τ at hmax
    linarith
  have value : 1-2*sSup (cubeValues T ht)=f z := by linarith
  rw [value]
  exact ⟨⟨z,hz,rfl⟩,by rintro _ ⟨y,hy,rfl⟩;exact hm hy⟩
/-- Least fixed word length for a menu of deterministic decoder words, allowing unused
messages. The companion exact message equivalence implements repeated message words. -/
theorem least_fixed_bits (hs : 0<s) {D:ℝ} (hD:0≤D) :
    IsLeast {b : ℕ | ∃ k, feasibleCard s D k ∧ k≤2^b}
      ⌈Real.log (K s D hs hD)/Real.log 2⌉₊ := by
  let k:=K s D hs hD
  have hk : 0<(k:ℝ) := Nat.cast_pos.mpr (K_positive hs hD)
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have eq (b:ℕ) : ⌈Real.log k/Real.log 2⌉₊ ≤ b ↔ k≤2^b := by
    rw [Nat.ceil_le,div_le_iff₀ hlog,←Real.log_pow]
    have hpow : 0<(2:ℝ)^b:=by positivity
    rw [Real.log_le_log_iff hk hpow]
    exact_mod_cast Iff.rfl
  constructor
  · exact ⟨k,K_attained hs hD,(eq _).mp le_rfl⟩
  · rintro b ⟨k',hfeas,hb⟩
    exact (eq _).mpr ((K_min hs hD hfeas).trans hb)
end
end StructureCompetition.Angular.WeightedCube
