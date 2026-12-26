module

public import RankCompetition.NR01.Menu
public import RankCompetition.NR01.Support

/-!
The least dictionary size with zero one-menu error is exactly nonnegative
rank. The same equivalence holds for every column subset in a finite menu.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01
open StructureCompetition Set

variable {n m j r : ℕ}

theorem normalized [NeZero n] {A : Fin n → Fin m → ℝ}
    (ha : ∀ i l, A i l ≤ 2) (hf : Factors A r) :
    ∃ (D : Dict n r) (a : Fin m → Coef r), ∀ l, readout D (a l) = columns A l := by
  obtain ⟨u,v,hu,hv,he⟩ := hf
  have aux (k : Fin r) : ∃ i, ∀ i', u i' k ≤ u i k := by
    obtain ⟨i,_,hh⟩ := Finset.exists_max_image Finset.univ (fun i => u i k) Finset.univ_nonempty
    exact ⟨i,fun i' => hh i' (Finset.mem_univ _)⟩
  choose p hp using aux
  have hdiv (i k) : u i k / u (p k) k ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (hu ..) (hu ..),?_⟩
    rcases (hu (p k) k).eq_or_lt with hz|hz
    · rw [←hz,div_zero]; norm_num
    · exact (div_le_one hz).mpr (hp k i)
  have hmul (l k) : u (p k) k * v k l ∈ Icc (0:ℝ) 2 := by
    refine ⟨mul_nonneg (hu ..) (hv ..),?_⟩
    apply le_trans _ (ha (p k) l)
    rw [he]
    exact Finset.single_le_sum (f:=fun j => u (p k) j * v j l)
      (fun _ _ => mul_nonneg (hu ..) (hv ..)) (Finset.mem_univ k)
  refine ⟨fun i k => ⟨_,hdiv i k⟩,fun l k => ⟨_,hmul l k⟩,?_⟩
  intro l
  ext i
  unfold readout columns
  rw [he]
  apply Finset.sum_congr rfl
  intro k _
  change u i k / u (p k) k * (u (p k) k * v k l) = _
  rcases (hu (p k) k).eq_or_lt with hz|hz
  · rw [show u i k = 0 from le_antisymm ((hp k i).trans hz.ge) (hu i k)]
    simp
  · field_simp

theorem output_one_iff [NeZero n] (A : Fin n → Fin m → ℝ) (ha : ∀ i l, A i l ≤ 2) :
    columns A ∈ outputs n m r 1 ↔ Factors A r := by
  rw [outputs_mem]
  constructor
  · rintro ⟨D,σ,a,h⟩
    refine ⟨fun i k => (D 0 i k).val,fun k l => (a l k).val,
      fun i k => (D 0 i k).property.1,fun k l => (a l k).property.1,?_⟩
    intro i l
    have e := h l
    rw [Subsingleton.elim (σ l) 0] at e
    exact (congrFun e i).symm
  · intro hf
    obtain ⟨D,a,h⟩ := normalized ha hf
    exact ⟨fun _ => D,fun _ => 0,a,h⟩

theorem threshold [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) (ha : ∀ i l, A i l ≤ 2) :
    menuValue A r 1 = 0 ↔ Factors A r :=
  (menuValue_zero_iff A r le_rfl).trans (output_one_iff A ha)

theorem slack_le (i j : Fin n) : slack n i j ≤ 2 := by
  unfold slack entry
  linarith [cos_le_one (theta n),neg_one_le_cos (((↑(2*i.val+1 : ℕ):ℝ) - ↑(2*j.val:ℕ)) * theta n)]

theorem polygon_threshold (hn : 3 ≤ n) :
    menuValue (slack n) r 1 = 0 ↔ Factors (slack n) r := by
  have : NeZero n := ⟨by omega⟩
  exact threshold _ slack_le

theorem polygon_adaptive_zero (hn : 3 ≤ n) (hr : 1 ≤ r) :
    W_inf (strategy (n:=n) (r:=r)) (range (columns (slack n))) = 0 := by
  have : NeZero n := ⟨by omega⟩
  let K := range (columns (slack n))
  let S := strategy (n:=n) (r:=r)
  have hk : IsCompact K := (finite_range _).isCompact
  have he : K.Nonempty := range_nonempty _
  obtain ⟨x,⟨l,rfl⟩,h,_⟩ := exists_max_infDist_globalClosure S hk he
  let k₀ : Fin r := ⟨0,hr⟩
  let D : Dict n r := fun i k => ⟨slack n i l/2,
    div_nonneg ((upper n hn).nonneg ..) (by norm_num),by linarith [slack_le i l]⟩
  let a : Coef r := fun k => if k=k₀ then ⟨2,by constructor <;> norm_num⟩
                              else ⟨0,by constructor <;> norm_num⟩
  have hs : readout D a = columns (slack n) l := by
    ext i
    unfold readout
    rw [Finset.sum_eq_single k₀]
    · simp [a,D,columns]
    · intro k _ hne
      simp [a,hne]
    · simp
  exact h.symm.trans (Metric.infDist_zero_of_mem (show columns (slack n) l ∈ globalClosure S from
    subset_closure (mem_iUnion.mpr ⟨D,a,hs⟩)))

/-- In the conjecture only strict positivity at the immediately preceding
width remains. A single dictionary suffices at all larger widths. -/
theorem exact_iff_gap (hn : 3 ≤ n) :
    Exact n (prediction n) ↔ 0 < menuValue (slack n) (prediction n-1) 1 := by
  have hm : 0 < prediction n := by
    have hk : 2 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (by norm_num;omega)
    unfold prediction; dsimp; split <;> omega
  have : NeZero n := ⟨by omega⟩
  have hnne : 0 ≤ menuValue (slack n) (prediction n-1) 1 := by
    rw [menuValue_eq _ _ le_rfl]
    exact Metric.infDist_nonneg
  rw [lt_iff_le_and_ne, and_iff_right hnne, ne_comm, ne_eq, polygon_threshold hn]
  constructor
  · exact fun h hf => (Nat.not_le.mpr (by omega : prediction n-1 < prediction n)) (h.2 hf)
  · refine fun h => ⟨upper n hn,?_⟩
    intro s hs
    by_contra! he
    exact h (Factors.pad hs (by omega))

end RankCompetition.NR01
