module

public import TensorFrontiers.TR10.Negative
public import TensorFrontiers.TR10.Formula

/-! A finite menu of ordinary dictionaries beats every power menu on the same compact set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology StructureCompetition
open scoped Classical

namespace TensorFrontiers.TR10


/-- The positive gap survives an unbounded number of choices between
dictionaries of 9215 power directions. Each dictionary permits arbitrary
complex coefficients. -/
theorem positive_menu_limit {m : ℕ} (hm : 9215 ≤ m) :
    0 < defect 3 m 9215 ∧
    Tendsto (fun j => W (menus 3 m 9215) (arena 3 m 9215) j)
      atTop (𝓝 (defect 3 m 9215)) := by
  refine ⟨lt_of_le_of_ne (defect_nonneg (by decide) _ _) ?_,menu_limit (by decide) _ _⟩
  obtain ⟨T,ht,hb,hs⟩ := gap hm
  intro he
  exact hs ((defect_zero_iff (by decide) _ _).mp he.symm T ht ((hb _).mpr le_rfl))

/-- In an ordinary dictionary the three factors in each direction can
differ. As with a power dictionary, the readout coefficients are free. -/
def ordinaryMenus (n r : ℕ) (A : Factors 3 n r) : Set (Tensor 3 n) :=
  Set.range (fun w : Fin r → ℂ => fun a => ∑ j, w j * ∏ i, A j i (a i))

theorem ordinary_union (n r : ℕ) :
    (⋃ A, ordinaryMenus n r A) = Set.range (cp (d := 3) (n := n) (r := r)) := by
  ext T
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨A,w,rfl⟩
    refine ⟨fun j i k => (if i = 0 then w j else 1) * A j i k, ?_⟩
    funext a
    simp [cp,Fin.prod_univ_three,mul_assoc]
  rintro ⟨A,rfl⟩
  exact ⟨A,fun _ => 1,by funext a; simp [cp]⟩

theorem ordinary_limit (n r : ℕ) :
    Tendsto (fun j => W (ordinaryMenus n r) (arena 3 n r) j) atTop (𝓝 0) := by
  have hc := compact_arena 3 n r
  have hn := nonempty_arena (by decide : 0 < 3) n r
  have hl : W_inf (ordinaryMenus n r) (arena 3 n r) = 0 := by
    apply le_antisymm _ (W_inf_nonneg _ hc hn)
    apply csSup_le (hn.image _)
    rintro _ ⟨T,hT,rfl⟩
    rw [globalClosure,ordinary_union]
    exact (Metric.infDist_zero_of_mem hT.2.2).le
  have h := tendsto_W_atTop (ordinaryMenus n r) hc hn (fun _ => ⟨_,0,rfl⟩)
  rwa [hl] at h

/-- The asymmetry in the two approximation models produces a strict
uniform gap already at a finite budget of ordinary dictionaries. -/
theorem finite_ordinary_advantage {m : ℕ} (hm : 9215 ≤ m) :
    ∃ (D : Finset (Factors 3 m 9215)) (hD : D.Nonempty),
      menuErr (ordinaryMenus m 9215) (arena 3 m 9215) D hD < obstruction 3 m 9215 ∧
      ∀ j : ℕ, 1 ≤ j → obstruction 3 m 9215 ≤ W (menus 3 m 9215) (arena 3 m 9215) j := by
  rw [exact_obstruction (by decide)]
  have he := (positive_menu_limit hm).1
  have h := (ordinary_limit m 9215).eventually (gt_mem_nhds he)
  obtain ⟨j,hj,hj'⟩ := (h.and (eventually_ge_atTop 1)).exists
  obtain ⟨_,⟨D,hD,_,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
    (W_set_nonempty (ordinaryMenus m 9215) _ hj') hj
  exact ⟨D,hD,hlt, fun _ hu => W_inf_le_W _ (compact_arena 3 m 9215)
    (nonempty_arena (by decide) _ _) (menu_nonempty _ _ _) hu⟩

end TensorFrontiers.TR10
