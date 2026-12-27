module

public import LogRank.RealMenuApprox
public import LogRank.RealMenuCriterion

/-! Menu widths over the full (generally infinite) family of real
linear subspaces of dimension at most q. This family is independent
of the table. A sufficiently good approximate menu gives an exact
row-generated menu without increasing the budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open StructureCompetition

variable {X Y : Type} [Fintype X] [Fintype Y] {q j : ℕ}

namespace RealMenu

/-- Arbitrary subspaces of dimension at most q in the ambient space. -/
abbrev FreeIndex (Y : Type) (q : ℕ) :=
  {L : Submodule ℝ (Y → ℝ) // Module.finrank ℝ L ≤ q}

instance free_nonempty (Y : Type) (q : ℕ) : Nonempty (FreeIndex Y q) :=
  ⟨⟨⊥,by simp⟩⟩

def freeStrategy (Y : Type) (q : ℕ) (i : FreeIndex Y q) : Set (Y → ℝ) := i.val

theorem freeStrategy_nonempty (Y : Type) (q : ℕ) (i : FreeIndex Y q) :
    (freeStrategy Y q i).Nonempty := ⟨0,i.val.zero_mem⟩

theorem freeStrategy_closed (Y : Type) [Fintype Y] (q : ℕ) (i : FreeIndex Y q) :
    IsClosed (freeStrategy Y q i) := i.val.isClosed_of_finiteDimensional

def asFree {f : X → Y → Bool} (i : Index f q) : FreeIndex Y q :=
  ⟨rowSpace f i.val,(rowSpace_dim f i.val).trans_le i.property⟩

open scoped Classical in
def nearRows (f : X → Y → Bool) (i : FreeIndex Y q) (t : ℝ) : Finset X :=
  Finset.univ.filter fun x => strategyErr (freeStrategy Y q) i ((bitMatrix f).row x) < t

theorem mem_nearRows (f : X → Y → Bool) (i : FreeIndex Y q) (t : ℝ) (x : X) :
    x ∈ nearRows f i t ↔ strategyErr (freeStrategy Y q) i ((bitMatrix f).row x) < t :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem nearRows_approx (f : X → Y → Bool) (i : FreeIndex Y q) (t : ℝ)
    (x : X) (hx : x ∈ nearRows f i t) : ∃ z ∈ i.val, dist ((bitMatrix f).row x) z < t := by
  have he := (mem_nearRows f i t x).mp hx
  rw [strategyErr_eq_infDist_S,Metric.infDist_lt_iff (freeStrategy_nonempty Y q i)] at he
  exact he

end RealMenu

open RealMenu

def freeMenuError (f : X → Y → Bool) (q j : ℕ) : ℝ :=
  W (freeStrategy Y q) (targets f) j

theorem freeMenu_nonneg (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    0 ≤ freeMenuError f q j :=
  (W_inf_nonneg _ (targets_compact f) (targets_nonempty f)).trans
    (W_inf_le_W _ (targets_compact f) (targets_nonempty f) (freeStrategy_nonempty Y q) hj)

theorem freeMenu_le_realMenu (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    freeMenuError f q j ≤ realMenuError f q j :=
  W_le_of_domination _ _ (targets_compact f) (targets_nonempty f) (strategy_nonempty f q)
    (fun i => ⟨asFree i,Set.Subset.rfl⟩) hj

/-- Rounding the infimum does not require attainment, even though the
strategy family can be infinite. The local rank bound p may exceed q. -/
theorem library_of_freeMenu_lt {f : X → Y → Bool} {p : ℕ} {t : ℝ} (hj : 0 < j)
    (h : freeMenuError f q j < t)
    (hround : ∀ (L : Submodule ℝ (Y → ℝ)), Module.finrank ℝ L ≤ q →
      ∀ S : Finset X, (∀ x ∈ S, ∃ z ∈ L, dist ((bitMatrix f).row x) z < t) → Thin f p S) :
    Library (Thin f p) Finset.univ j := by
  classical
  obtain ⟨_,⟨T,hT,hc,rfl⟩,hlt⟩ :=
    exists_lt_of_csInf_lt (W_set_nonempty (freeStrategy Y q) (targets f) hj) h
  refine ⟨T.image (fun i => nearRows f i t),Finset.card_image_le.trans hc,?_,?_⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    exact hround i.val i.property _ (nearRows_approx f i t)
  intro x _
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hT
    (fun i => strategyErr (freeStrategy Y q) i ((bitMatrix f).row x))
  refine ⟨nearRows f i t,Finset.mem_image_of_mem _ hi,(mem_nearRows f i t x).mpr ?_⟩
  exact he.symm.trans_lt ((menuPointErr_le_menuErr _ (targets_compact f) T hT
    (row_target f x)).trans_lt hlt)

theorem freeMenu_lt_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    freeMenuError f q j < freeRadius q ↔ Library (Thin f q) Finset.univ j := by
  constructor
  · exact fun h => library_of_freeMenu_lt hj h (fun L hL _ => thin_of_approx L hL)
  intro h
  exact (freeMenu_le_realMenu f q hj).trans_lt
    (((realMenu_zero_iff f q hj).mpr h).trans_lt (freeRadius_pos q))

theorem freeMenu_zero_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    freeMenuError f q j = 0 ↔ Library (Thin f q) Finset.univ j := by
  exact ⟨fun h => (freeMenu_lt_iff f q hj).mp (h.trans_lt (freeRadius_pos q)),
    fun h => le_antisymm ((freeMenu_le_realMenu f q hj).trans ((realMenu_zero_iff f q hj).mpr h).le)
      (freeMenu_nonneg f q hj)⟩

theorem freeMenu_gap_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    freeRadius q ≤ freeMenuError f q j ↔ ¬ Library (Thin f q) Finset.univ j := by
  rw [← freeMenu_lt_iff f q hj,not_lt]

theorem freeMenu_adaptive (f : X → Y → Bool) (hq : 0 < q) :
    W_inf (freeStrategy Y q) (targets f) = 0 := by
  classical
  obtain ⟨z,hz,he,_⟩ := exists_max_infDist_globalClosure (freeStrategy Y q)
    (targets_compact f) (targets_nonempty f)
  rw [← he]
  apply Metric.infDist_zero_of_mem
  apply subset_closure
  rcases targets_cases hz with rfl | ⟨x,rfl⟩
  · exact Set.mem_iUnion.mpr ⟨⟨⊥,by simp⟩,Submodule.zero_mem _⟩
  have hs : Thin f q {x} := by
    apply (Matrix.rank_le_card_height _).trans
    rw [Fintype.card_coe,Finset.card_singleton]
    exact hq
  exact Set.mem_iUnion.mpr ⟨asFree (f := f) (q := q) ⟨{x},hs⟩,
    row_mem f (Finset.mem_singleton_self x)⟩

theorem freeMenu_advantage_iff (f : X → Y → Bool) (hq : 0 < q) :
    freeRadius q ≤ Gamma (freeStrategy Y q) (targets f) ↔ q < (bitMatrix f).rank := by
  change freeRadius q ≤ freeMenuError f q 1 - W_inf (freeStrategy Y q) (targets f) ↔ _
  rw [freeMenu_adaptive f hq,sub_zero,freeMenu_gap_iff f q Nat.zero_lt_one,
    ← realMenu_zero_iff f q Nat.zero_lt_one,realMenu_one_iff,not_le]

def freeMenuMin (f : X → Y → Bool) (q j : ℕ) : ℝ :=
  min (freeMenuError f q j) (freeMenuError (Function.swap f) q j)

theorem freeMenuMin_lt_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    freeMenuMin f q j < freeRadius q ↔ StripLibrary f q j := by
  rw [freeMenuMin,min_lt_iff,freeMenu_lt_iff f q hj,freeMenu_lt_iff (Function.swap f) q hj]
  rfl

theorem freeMenuMin_zero_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    freeMenuMin f q j = 0 ↔ StripLibrary f q j := by
  have hnn := le_min (freeMenu_nonneg f q hj) (freeMenu_nonneg (Function.swap f) q hj)
  refine ⟨fun h => (freeMenuMin_lt_iff f q hj).mp (h.trans_lt (freeRadius_pos q)),
    fun h => le_antisymm ?_ hnn⟩
  rw [freeMenuMin,min_le_iff]
  exact h.imp (fun hh => ((freeMenu_zero_iff f q hj).mpr hh).le)
    (fun hh => ((freeMenu_zero_iff (Function.swap f) q hj).mpr hh).le)

/-- Simultaneous approximation of all actual rows or all actual columns
by a finite union of arbitrary low-dimensional real subspaces. -/
def PolyFreeApprox : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let r := (bitMatrix f).rank
    freeMenuMin f ((r+1)/2) (2^(A * height r ^ p)) < freeRadius ((r+1)/2)

theorem claim_iff_free_approx : Claim ↔ PolyFreeApprox := by
  rw [claim_iff_real_menu]
  constructor
  · rintro ⟨A,p,h⟩
    exact ⟨A,p,fun X Y _ _ f => (freeMenuMin_lt_iff f _ (Nat.two_pow_pos _)).mpr
      ((realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mp (h X Y f))⟩
  rintro ⟨A,p,h⟩
  exact ⟨A,p,fun X Y _ _ f => (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mpr
    ((freeMenuMin_lt_iff f _ (Nat.two_pow_pos _)).mp (h X Y f))⟩

end LogRank
