module
public import CommonTest
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real
open scoped Classical
noncomputable section
variable {s r n : ℕ}
/-- One sampled list is used for all input words; these are precisely its error supports. -/
def wordErrors (σ : Word s) : Word s ≃ Finset (Fin s) where
  toFun τ:=diffs τ σ
  invFun A:=flip σ A
  left_inv τ:=flip_diffs τ σ
  right_inv A:=diffs_flip σ A
def rotated (σ : Word s) : (Fin n→Word s) ≃ (Fin n→Finset (Fin s)) :=
  (Equiv.refl (Fin n)).arrowCongr (wordErrors σ)
theorem rotated_apply (σ : Word s) (X : Fin n → Word s) (k : Fin n) :
    rotated σ X k = diffs (X k) σ := rfl

theorem exists_common_sample (hr : 0<r) (hrs : 2*r≤s) :
    ∃ X : Fin (sampleBudget s r) → Word s, ∀ σ : Word s,
      (fun _ : Fin s => (r:ℝ)/s) ∈ hitHull r (rotated σ X) := by
  let n:=sampleBudget s r
  let m:=shellJ (shellDelta s r)*s
  let H:=failedHits s r n
  let E (σ : Word s) := H.map (rotated σ).symm.toEmbedding
  let bad := Finset.univ.biUnion E
  have e (σ : Word s) : (E σ).card=H.card := Finset.card_map _
  have hc : Fintype.card (Word s) = 2^s := by simp [Word,Fintype.card_pi]
  have hu : bad.card ≤ 2^s*H.card := calc
    _ ≤ ∑σ : Word s,(E σ).card := card_biUnion_le
    _ = _ := by simp [e,hc]
  let p := Real.exp (-10*(s:ℝ))+Real.exp (-(m:ℝ)/4)
  let C:ℝ:=2^s
  have hC : 0<C := pow_pos (by norm_num) _
  have hH : (H.card:ℝ)≤p*C^n := (div_le_iff₀ (pow_pos hC n)).mp (hits_fail_probability hr hrs)
  have hR : C*p<1 := strict_union_budget hr hrs
  have hb : (bad.card:ℝ) < C^n := calc
    _ ≤ C*H.card := by dsimp [C];exact_mod_cast hu
    _ ≤ C*(p*C^n) := mul_le_mul_of_nonneg_left hH hC.le
    _ = (C*p)*C^n := (mul_assoc _ _ _).symm
    _ < 1*C^n := mul_lt_mul_of_pos_right hR (pow_pos hC n)
    _ = _ := one_mul _
  have hbNat : bad.card < (2^s)^n := by dsimp [C] at hb;exact_mod_cast hb
  have hc' : Finset.univ.card (α:=Fin n→Word s)=(2^s)^n := by simp [Fintype.card_pi,hc]
  have hExists : ∃ X : Fin n→Word s, X ∉ bad := by
    by_contra! hall
    have hall' : (Finset.univ:Finset (Fin n→Word s)) ⊆ bad := fun X _ => hall X
    have hle := Finset.card_le_card hall'
    rw [hc'] at hle
    omega
  obtain ⟨X,hbad⟩ := hExists
  refine ⟨X,fun σ => ?_⟩
  by_contra hf
  apply hbad
  apply Finset.mem_biUnion.mpr ⟨σ,mem_univ _,?_⟩
  exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hf⟩,(rotated σ).symm_apply_apply _⟩

theorem dot_errors (w : Fin s → ℝ) (σ τ : Word s) :
    dotLin w (shellVector (diffs τ σ))=disagreement w σ τ := by
  simp only [dotLin_apply,shellVector,diffs,mem_filter,mem_univ,true_and,disagreement]
  apply sum_congr rfl;intro i _
  by_cases h : σ i=τ i
  · simp [h]
  · simp [h,Ne.symm h]

theorem K_common_upper {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0<D) (hhalf : D<1/2)
    (hr : 0<⌊D*s⌋₊) :
    let r:=⌊D*s⌋₊
    let m:=shellJ (shellDelta s r)*s
    K s D hs hD.le ≤ ⌈2*(m:ℝ)*(2:ℝ)^s/(s.choose r:ℝ)⌉₊ := by
  let r:=⌊D*s⌋₊
  have hs' : (0:ℝ)<s := Nat.cast_pos.mpr hs
  have he : (r:ℝ) ≤ D*s := Nat.floor_le (by positivity)
  have hrs : 2*r≤s := by
    exact_mod_cast (show 2*(r:ℝ)≤s by nlinarith only [he,mul_lt_mul_of_pos_right hhalf hs'])
  have hRatio := (div_le_iff₀ hs').mpr he
  let n:=sampleBudget s r
  obtain ⟨X,hX⟩ := exists_common_sample hr hrs
  let T:=Finset.univ.image X
  have hn : 0<n := by
    by_contra! h
    have hz : n=0 := by omega
    have hx := hX (fun _=>false)
    have hnone : Set.range (rotated (fun _=>false) X) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨k,_⟩
      have hk : k.val<n := k.isLt
      omega
    simp [hitHull,hnone] at hx
  have ht : T.Nonempty := ⟨_,mem_image_of_mem X (mem_univ (⟨0,hn⟩ : Fin n))⟩
  have hcard : T.card ≤ n := (Finset.card_image_le).trans_eq (by simp [n,r])
  apply (K_min hs hD.le (k:=T.card) ?_).trans hcard
  refine ⟨T,ht,rfl,(exists_good_word_iff hs T ht D).mpr ?_⟩
  intro σ w _ hsum
  by_contra! h
  have hsub : hitHull r (rotated σ X) ⊆ {z | D<dotLin w z} := by
    apply convexHull_min _ (convex_halfSpace_gt (dotLin w).isLinear D)
    rintro _ ⟨_,⟨⟨k,rfl⟩,_⟩,rfl⟩
    change D<dotLin w (shellVector (diffs (X k) σ))
    rw [dot_errors]
    exact h _ (mem_image_of_mem _ (mem_univ k))
  have hp := hsub (hX σ)
  change D<dotLin w (fun _=> (r:ℝ)/s) at hp
  rw [dotLin_apply,←Finset.sum_mul,hsum,one_mul] at hp
  exact not_lt_of_ge hRatio hp
end
end StructureCompetition.Angular.WeightedCube
