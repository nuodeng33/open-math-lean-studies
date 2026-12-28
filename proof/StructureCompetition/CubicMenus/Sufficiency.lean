module

public import StructureCompetition.CubicMenus.Necessity
public import StructureCompetition.CubicMenus.LimitRadial

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {u v i j : ℕ}

lemma card_slots {l r : ℕ} (hr : r ≤ n) (hl : l ≤ r) :
    (Finset.univ.filter fun k : Fin n => l ≤ k.val ∧ k.val < r).card = r-l := by
  have he : (Finset.univ.filter fun k : Fin n => l ≤ k.val ∧ k.val < r) =
      (Finset.univ.filter fun k : Fin n => k.val < r) \
      (Finset.univ.filter fun k : Fin n => k.val < l) := by
    ext k
    simp
    omega
  rw [he,Finset.card_sdiff_of_subset,card_left hr,card_left (hl.trans hr)]
  intro k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans_le hl⟩

lemma high_flat_witness (ht : 0 < t) (hw : 0 < w) (hu : 0 < u)
    (h : p+u+j ≤ n) (z b : ℝ) :
    w^t ≤ highTail b t (flat n (p+u) j (level b t w u) z) p := by
  let S := Finset.univ.filter fun k : Fin n => n-(p+u) ≤ k.val ∧ k.val < n-p
  have hcard : S.card = u := by
    rw [card_slots (Nat.sub_le _ _) (by omega)]
    omega
  have hflat (k) (hk : k ∈ S) : flat n (p+u) j (level b t w u) z k = level b t w u := by
    have hk' := (Finset.mem_filter.mp hk).2
    rw [flat,ite_eq_right (by omega),ite_eq_left hk'.1]
  let f := fun k => max (flat n (p+u) j (level b t w u) z k - b) 0 ^ t
  calc
    _ = ∑ k ∈ S, f k := by
      rw [Finset.sum_congr (s₂ := S) (g := fun _ => max (level b t w u-b) 0 ^ t) rfl
        (fun k hk => by simp only [f,hflat k hk]),Finset.sum_const,hcard,nsmul_eq_mul,
        tail_at_level ht hw hu]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.2⟩)
      fun _ _ _ => Real.rpow_nonneg (le_max_right _ _) _

lemma low_flat_witness (ht : 0 < t) (hw : 0 < w) (hv : 0 < v)
    (h : i+(q+v) ≤ n) (z b : ℝ) :
    w^t ≤ lowTail b t (flat n i (q+v) z (level b t w v)) q := by
  let S := Finset.univ.filter fun k : Fin n => q ≤ k.val ∧ k.val < q+v
  have hcard : S.card = v := by
    rw [card_slots (by omega) (by omega)]
    omega
  have hflat (k) (hk : k ∈ S) : -flat n i (q+v) z (level b t w v) k = level b t w v := by
    rw [flat,ite_eq_left (Finset.mem_filter.mp hk).2.2,neg_neg]
  let f := fun k => max (-flat n i (q+v) z (level b t w v) k - b) 0 ^ t
  calc
    _ = ∑ k ∈ S, f k := by
      rw [Finset.sum_congr (s₂ := S) (g := fun _ => max (level b t w v-b) 0 ^ t) rfl
        (fun k hk => by simp only [f,hflat k hk]),Finset.sum_const,hcard,nsmul_eq_mul,
        tail_at_level ht hw hv]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.1⟩)
      fun _ _ _ => Real.rpow_nonneg (le_max_right _ _) _

/-- A certificate with just two nonzero levels. -/
def FlatWitness (b t w : ℝ) (T : Finset (Fin (n+1))) : Prop :=
  ∃ (i j : ℕ) (r s : ℝ), i+j ≤ n ∧ 0 ≤ r ∧ 0 ≤ s ∧
    (i:ℝ)*r^t + (j:ℝ)*s^t ≤ 1 ∧
    ∀ p ∈ T, w^t ≤ highTail b t (flat n i j r s) p.val ∨
               w^t ≤ lowTail b t (flat n i j r s) (n-p.val)

theorem flatWitness_of_test (ht : 0 < t) (hb : 0 ≤ b) (hw : 0 < w)
    {T : Finset (Fin (n+1))} (h : MenuTest b t w T) : FlatWitness b t w T := by
  rcases h with ⟨p,hp,u,hu,hpu,hc⟩|⟨q,hq,v,hv,hqv,hc⟩|⟨p,q,hpq,u,v,hu,hv,hs,hc⟩
  · have h : p.val+u+0 ≤ n := by omega
    refine ⟨p.val+u,0,level b t w u,0,h,(hb.trans (level_gt hw hu).le),le_rfl,?_,?_⟩
    · rw [Nat.cast_zero,zero_mul,add_zero]
      exact hc
    · intro k hk
      exact Or.inl ((high_flat_witness ht hw hu h 0 b).trans
        (highTail_anti _ _ _ (Fin.mk_le_mk.mp (hp.2 hk))))
  · have h : 0+(n-q.val+v) ≤ n := by omega
    refine ⟨0,n-q.val+v,0,level b t w v,h,le_rfl,(hb.trans (level_gt hw hv).le),?_,?_⟩
    · rw [Nat.cast_zero,zero_mul,zero_add]
      exact hc
    · intro k hk
      exact Or.inr ((low_flat_witness ht hw hv h 0 b).trans
        (lowTail_anti _ _ _ (Nat.sub_le_sub_left (Fin.mk_le_mk.mp (hq.2 hk)) n)))
  · have h : (p.val+u)+(n-q.val+v) ≤ n := by omega
    refine ⟨p.val+u,n-q.val+v,level b t w u,level b t w v,h,
      hb.trans (level_gt hw hu).le,hb.trans (level_gt hw hv).le,hc,?_⟩
    intro k hk
    rcases hpq.2.2.2 k hk with hk'|hk'
    · exact Or.inl ((high_flat_witness ht hw hu h _ b).trans
        (highTail_anti _ _ _ (Fin.mk_le_mk.mp hk')))
    · exact Or.inr ((low_flat_witness ht hw hv h _ b).trans
        (lowTail_anti _ _ _ (Nat.sub_le_sub_left (Fin.mk_le_mk.mp hk') n)))

theorem flatWitness_matrix (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    {T : Finset (Fin (n+1))} (h : FlatWitness b t w T) :
    ∃ Y : HermitianMat 𝕜 n, MatrixPolynomial.schattenNorm t Y ≤ 1 ∧
      (∃ i j r s, i+j ≤ n ∧ 0 ≤ r ∧ 0 ≤ s ∧ Y.sortedEig = flat n i j r s) ∧
      ∀ p ∈ T, w ≤ strategyErr (normCut ht b) p (schattenEquiv 𝕜 n ht Y) := by
  obtain ⟨i,j,r,s,hij,hr,hs,hm,hT⟩ := h
  have ht' : 0 < t := by linarith
  let Y : HermitianMat 𝕜 n := HermitianMat.diag (flat n i j r s)
  have he : Y.sortedEig = flat n i j r s := HermitianMat.sortedEig_diag (flat_mono hr hs)
  refine ⟨Y,?_,⟨i,j,r,s,hij,hr,hs,he⟩,fun p hp => ?_⟩
  · rw [← mass_le_one_iff ht',he,flat_mass hij hr hs ht']
    exact hm
  · rw [← Real.rpow_le_rpow_iff hw.le (strategyErr_nonneg _ _ _) ht',
      strategyErr_normCut_eq_tails ht hb,he]
    rcases hT p hp with h₁|h₂
    · exact h₁.trans (le_add_of_nonneg_right (lowTail_nonneg _ _ _ _))
    · exact h₂.trans (le_add_of_nonneg_left (highTail_nonneg _ _ _ _))

end StructureCompetition.CubicMenus
