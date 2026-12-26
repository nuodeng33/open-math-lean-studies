module

public import RankCompetition.NR01.Threshold

/-! Consequences for simultaneous and adaptive computation of polygon columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01
open StructureCompetition Set

variable {n m j r : ℕ}

/-- Concatenate all dictionaries and zero the readouts of the unused ones. -/
theorem concatenate [NeZero m] {A : Fin n → Fin m → ℝ} (hj : 1 ≤ j)
    (h : menuValue A r j = 0) : Factors A (j*r) := by
  obtain ⟨D,σ,a,ha⟩ := outputs_mem.mp ((menuValue_zero_iff A r hj).mp h)
  let e : Fin (j*r) ≃ Fin j × Fin r := finProdFinEquiv.symm
  let v (q : Fin j × Fin r) (l : Fin m) : ℝ :=
    if σ l = q.1 then (a l q.2).val else 0
  refine ⟨fun i k => (D (e k).1 i (e k).2).val,fun k => v (e k),
    fun _ _ => (D ..).property.1,?_,?_⟩
  · intro k l
    dsimp only [v]; split
    · exact (a ..).property.1
    · exact le_rfl
  · intro i l
    rw [Equiv.sum_comp e (fun q => (D q.1 i q.2).val * v q l), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (σ l)]
    · simpa only [v,ite_true,readout,columns] using (congrFun (ha l) i).symm
    · intro q _ hn
      simp [v,Ne.symm hn]
    · simp

theorem by_groups (hn : 3 ≤ n) (hj : 1 ≤ j) (hc : n ≤ j*r) :
    menuValue (slack n) r j = 0 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let e : Fin n ↪ Fin j × Fin r :=
    (Fin.castLEEmb hc).trans finProdFinEquiv.symm.toEmbedding
  let g := Function.invFun e
  let D (t : Fin j) : Dict n r := fun i k => ⟨slack n i (g (t,k))/2,
    div_nonneg ((upper n hn).nonneg ..) (by norm_num),by linarith [slack_le i (g (t,k))]⟩
  let a (l : Fin n) : Coef r := fun k => if k = (e l).2 then ⟨2,by constructor <;> norm_num⟩
    else ⟨0,by constructor <;> norm_num⟩
  rw [menuValue_zero_iff _ _ hj,outputs_mem]
  refine ⟨D,fun l => (e l).1,a,?_⟩
  intro l
  ext i
  unfold readout
  rw [Finset.sum_eq_single (e l).2]
  · have hg : g (e l) = l := Function.leftInverse_invFun e.injective l
    simp [a,D,columns,hg]
  · intro k _ hne
    simp [a,hne]
  · simp

/-- A Sperner bound separately within each strategy's assigned columns. -/
theorem count_by_fiber {σ : Fin n → Fin j} {s : Fin n → Finset (Fin r)}
    (h : ∀ i l, σ i = σ l → s i ⊆ s l → i=l) :
    n ≤ j * r.choose (r/2) := by
  classical
  let F (k : Fin j) := Finset.univ.filter (fun l => σ l = k)
  have bound (k : Fin j) : (F k).card ≤ r.choose (r/2) := by
    have he {i l} (hi : i ∈ F k) (hl : l ∈ F k) : σ i = σ l :=
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hl).2.symm
    have hi : Set.InjOn s (F k) := fun i hi l hl e => h i l (he hi hl) (by rw [e])
    have ha : IsAntichain (· ⊆ ·) (↑((F k).image s) : Set (Finset (Fin r))) := by
      intro x hx y hy hne hle
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
      exact hne (congrArg s (h i l (he hi hl) hle))
    simpa only [Fintype.card_fin,Finset.card_image_iff.mpr hi] using ha.sperner
  have hc := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => bound k)
  unfold F at hc
  rw [Finset.sum_card_fiberwise_eq_card_filter] at hc
  simpa using hc

theorem by_sperner (hn : 3 ≤ n) (hj : 1 ≤ j) (h : menuValue (slack n) r j = 0) :
    n ≤ j * r.choose (r/2) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D,σ,a,ha⟩ := outputs_mem.mp ((menuValue_zero_iff _ r hj).mp h)
  let v := fun k l => (a l k).val
  refine count_by_fiber (σ:=σ) (s:=colSupp v) ?_
  intro i l hil hs
  by_contra hne
  obtain ⟨x,hp,hz⟩ := sepRow hn hne
  have hx : ∑ k, (D (σ l) x k).val * v k l = 0 := (congrFun (ha l) x).trans hz
  have hv := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (D (σ l) x k).property.1 (a l k).property.1)).mp hx
  apply hp.ne'
  have hy := congrFun (ha i) x
  rw [hil] at hy
  refine hy.symm.trans (Finset.sum_eq_zero ?_)
  intro k hk
  by_cases hki : v k i = 0
  · exact mul_eq_zero_of_right _ hki
  have hnz : v k l ≠ 0 := (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hk,hki⟩))).2
  exact mul_eq_zero_of_left ((mul_eq_zero.mp (hv k hk)).resolve_right hnz) _

theorem small_menu_exact (hn : 3 ≤ n) (hj : 1 ≤ j) (hr : 1 ≤ r) (hs : r ≤ 3) :
    menuValue (slack n) r j = 0 ↔ n ≤ j*r := by
  refine ⟨fun h => ?_,by_groups hn hj⟩
  rw [←show r.choose (r/2) = r by interval_cases r <;> decide]
  exact by_sperner hn hj h

end RankCompetition.NR01
