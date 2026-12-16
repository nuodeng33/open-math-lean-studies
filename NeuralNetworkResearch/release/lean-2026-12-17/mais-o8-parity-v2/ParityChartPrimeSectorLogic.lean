import ParityChartPrimeNormalize

/-! Index all actual open-sector masks by the canonical 69 prefixes and
67 proper suffixes in coin order. The coefficient table is the signed
two-coordinate Appendix B residue, not a discretization of the chart. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem ordered_prefix (P : ℕ → Prop) (n : ℕ)
    (hm : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → P j → P i) :
    ∃ k ≤ n, ∀ i, 1 ≤ i → i ≤ n → (P i ↔ i ≤ k) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi hn => by omega⟩
  | succ n IH =>
    by_cases h : P (n+1)
    · exact ⟨n+1,le_rfl,fun i hi hn => ⟨fun _ => hn,fun _ => hm i (n+1) hi hn le_rfl h⟩⟩
    · obtain ⟨k,hk,hI⟩ := IH (fun i j hi hj hn => hm i j hi hj (by omega))
      refine ⟨k,by omega,fun i hi hn => ?_⟩
      by_cases hf : i ≤ n
      · exact hI i hi hf
      · have he : i=n+1 := by omega
        exact ⟨fun hP => False.elim (h (he ▸ hP)),fun hP => by omega⟩

def maskAffine (U : Hidden3) (j : ℕ) :=
  U.1+255*U.2.1+(5*U.2.1+12*U.2.2)*(j:ℝ)

theorem tied_mask_affine (U : Hidden3) {i : Site} {j : ℕ}
    (hp : p i=255+5*j) (hc : c i=12*j) : g U i=maskAffine U j := by
  rw [g,gate,x,maskAffine,hp,hc]
  push_cast
  ring

theorem realized_tie_order {b : OrthonormalBasis (Fin 3) ℝ E3} (m : OpenMasks b) :
    ∃ U : Hidden3, ∀ j, 1 ≤ j → j ≤ 68 →
      (Length827Bridge.onTie (openChoice m) j=true ↔ 0 < maskAffine U j) := by
  obtain ⟨y,hy⟩ := m.property.2
  refine ⟨planeH b y,fun j hj hj' => ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := (Length827Grid.tie_iff (12*j) (255+5*j)).mpr
    ⟨j,hj,hj',rfl,rfl⟩
  obtain ⟨i,hp,hc⟩ := (encoding_bijective _ _ h3 h1 h2 h4.symm).exists
  have hi : H (i : Site)=0 := by rw [H,hp,hc]; exact h5
  have hm := (openChoice_members m hi).trans (hy i hi).2
  rw [pattern_iff,hi] at hm
  simp only [lt_self_iff_false,true_and,false_or] at hm
  rw [tied_mask_affine _ hp hc,hp,hc] at hm
  exact hm

def sectorMask (k : ℕ) : Choice :=
  if k ≤ 68 then fun c _ => decide (c ≤ 12*k) else fun c _ => decide (12*(k-68)<c)

theorem openMask_sector {b : OrthonormalBasis (Fin 3) ℝ E3} (m : OpenMasks b) :
    ∃ k < 136, ∀ j, 1 ≤ j → j ≤ 68 →
      Length827Bridge.onTie (openChoice m) j=Length827Bridge.onTie (sectorMask k) j := by
  obtain ⟨U,hU⟩ := realized_tie_order m
  by_cases h : 5*U.2.1+12*U.2.2  ≤  0
  · obtain ⟨k,hk,hK⟩ := ordered_prefix (fun j => 0 < maskAffine U j) 68 (by
      intro i j hi hij hj hJ
      have hr : (i:ℝ) ≤ j := by exact_mod_cast hij
      have hh := mul_le_mul_of_nonpos_left hr h
      unfold maskAffine at *
      linarith only [hh,hJ])
    refine ⟨k,by omega,fun j hj hj' => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hU _ hj hj',hK _ hj hj']
    simp only [Length827Bridge.onTie,sectorMask,if_pos hk,decide_eq_true_eq]
    omega
  · obtain ⟨k,hk,hK⟩ := ordered_prefix (fun j => ¬0 < maskAffine U j) 68 (by
      intro i j hi hij hj hJ
      have hr : (i:ℝ) ≤ j := by exact_mod_cast hij
      have hh := mul_le_mul_of_nonneg_left hr (le_of_lt (lt_of_not_ge h))
      unfold maskAffine at *
      linarith only [hh,not_lt.mp hJ])
    have hS (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 68) : 0 < maskAffine U j ↔ k < j := by
      have hh := not_congr (hK j hj hj')
      simpa only [not_not,not_le] using hh
    by_cases h0 : k=0
    · refine ⟨68,by omega,fun j hj hj' => ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [hU _ hj hj',hS _ hj hj',h0]
      simp only [Length827Bridge.onTie,sectorMask,if_pos (show 68 ≤ (68:ℕ) from le_rfl),
        decide_eq_true_eq]
      omega
    by_cases h68 : k=68
    · refine ⟨0,by omega,fun j hj hj' => ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [hU _ hj hj',hS _ hj hj',h68]
      simp only [Length827Bridge.onTie,sectorMask,if_pos (show 0 ≤ (68:ℕ) by decide),decide_eq_true_eq]
      omega
    refine ⟨68+k,by omega,fun j hj hj' => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hU _ hj hj',hS _ hj hj']
    simp only [Length827Bridge.onTie,sectorMask,if_neg (show ¬68+k ≤ 68 by omega),
      decide_eq_true_eq]
    omega

theorem onTie_mask_inj {b : OrthonormalBasis (Fin 3) ℝ E3} {m n : OpenMasks b}
    (he : ∀ j, 1 ≤ j → j ≤ 68 →
      Length827Bridge.onTie (openChoice m) j=Length827Bridge.onTie (openChoice n) j) :
    m=n := by
  apply openChoice_tied_injective b
  ext i
  by_cases hi : H i=0
  · obtain ⟨hc,hp,hj,_⟩ := tie_index hi
    let j := c i/12-1+1
    have hh := he j (by unfold j;omega) (by unfold j;omega)
    change c i=12*j at hc
    change p i=255+5*j at hp
    simp only [mem_filter,hi,and_true,pattern_iff,lt_self_iff_false,true_and,false_or]
    rw [hp,hc]
    exact Iff.of_eq (congrArg (fun q : Bool => q=true) hh)
  · simp [hi]

theorem same_omissions (m n : Choice) (f : Length827Grid.Field)
    (he : ∀ i, 1 ≤ i → i ≤ 68 → Length827Bridge.onTie m i=Length827Bridge.onTie n i) :
    Length827Bridge.skipped f m 68=Length827Bridge.skipped f n 68 := by
  rw [skip_sum,skip_sum]
  apply sum_congr rfl
  intro i hi
  have hh := he (i+1) (by omega) (mem_range.mp hi)
  simp only [charge,Length827Bridge.onTie] at hh ⊢
  rw [hh]


#print axioms openMask_sector


end MAIS.CoinLine.ParityChart
