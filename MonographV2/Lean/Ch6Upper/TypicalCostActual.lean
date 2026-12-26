module

public import Ch6Upper.TypicalCostEndpoints
public import Ch6Upper.RationalTypicalIdentity
public import Connections.DegreeTwenty

/-! Proposition 6.2 (`TYPICAL-COST.md` §1, pp. 117–118): exact-degree target space,
semialgebraic cost strata, dense regular union, min/max typical cost endpoints,
`d(m)` without downward-closure assumptions, and rational identity characterization of `min T_r`. -/
@[expose] public section

namespace Ch6Upper.TypicalCost

open Set Polynomial MultiplicationBudget
open scoped Topology Classical
noncomputable section

abbrev Targets (r : ℕ) := {v : Vec r // v (Fin.last r) ≠ 0}
def E (m r : ℕ) : Set (Targets r) := {x | x.val ∈ RationalChart.outputs m r}
def H (m r : ℕ) : Set (Targets r) := (closure (E m r))ᶜ

instance (r : ℕ) : Nonempty (Targets r) :=
  ⟨⟨fun _ => 1, one_ne_zero⟩⟩

theorem E_mono {m n r : ℕ} (h : m ≤ n) : E m r ⊆ E n r := by
  rintro x ⟨p, k, hk, hp, hd, he⟩
  exact ⟨p, k, hk.trans h, hp, hd, he⟩

theorem target_horner (r : ℕ) (hr : 0 < r) (x : Targets r) : x ∈ E (r - 1) r := by
  obtain ⟨p, _, hpd, hentries⟩ := MultiplicationBudget.OneHole.realize x.val x.property
  exact ⟨p, r - 1, le_rfl, actual_horner r hr p hpd, hpd, hentries⟩

def cost (r : ℕ) (hr : 0 < r) (x : Targets r) : ℕ :=
  Nat.find (show ∃ m, x ∈ E m r from ⟨r - 1, target_horner r hr x⟩)

theorem cost_le_iff (r : ℕ) (hr : 0 < r) (x : Targets r) (m : ℕ) :
    cost r hr x ≤ m ↔ x ∈ E m r := by
  let h : ∃ m, x ∈ E m r := ⟨r - 1, target_horner r hr x⟩
  change Nat.find h ≤ m ↔ _
  exact ⟨fun hm => E_mono hm (Nat.find_spec h), fun hm => Nat.find_min' h hm⟩

theorem cost_bound (r : ℕ) (hr : 0 < r) (x : Targets r) : cost r hr x ≤ r - 1 :=
  (cost_le_iff r hr x (r - 1)).mpr (target_horner r hr x)

theorem available_eq (r : ℕ) (hr : 0 < r) (m : ℕ) :
    available (cost r hr) m = E m r :=
  Set.ext fun x => cost_le_iff r hr x m

def ambientStratum (r j : ℕ) : Set (Vec r) :=
  {v | v ∈ AlgebraicBoundary.exactOutputs j r ∧
       ∀ k : Fin j, v ∉ AlgebraicBoundary.exactOutputs k.val r}

theorem ambientStratum_ratSemi (r j : ℕ) :
    RatSemi (fun v => v ∈ ambientStratum r j) :=
  (actual_exact_ratSemi j r).and (RatSemi.all_finite (fun k : Fin j =>
    (actual_exact_ratSemi k.val r).neg))

theorem ambientStratum_iff (r : ℕ) (hr : 0 < r) (j : ℕ) (x : Targets r) :
    x.val ∈ ambientStratum r j ↔ cost r hr x = j := by
  constructor
  · rintro ⟨⟨_, he⟩, hprev⟩
    have hle := (cost_le_iff r hr x j).mpr he
    apply le_antisymm hle
    by_contra hn
    have hc : cost r hr x < j := by omega
    exact hprev ⟨cost r hr x, hc⟩ ⟨x.property, (cost_le_iff r hr x _).mp le_rfl⟩
  · intro hj
    refine ⟨⟨x.property, (cost_le_iff r hr x j).mp (by omega)⟩, ?_⟩
    rintro k ⟨_, hk⟩
    have hh := (cost_le_iff r hr x k.val).mpr hk
    have := k.isLt
    omega

private theorem common_patch {n : ℕ} (A : ℕ → Set (Fin n → ℝ))
    (hA : ∀ j, RatSemi (fun x => x ∈ A j))
    (s : Finset ℕ) (U : Set (Fin n → ℝ)) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧
      ∀ j ∈ s, V ⊆ A j ∨ Disjoint V (A j) := by
  induction s using Finset.induction_on generalizing U with
  | empty => exact ⟨U, subset_rfl, ho, hn, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨V, hVU, hVo, hVn, hV⟩ := ih U ho hn
    obtain ⟨W, hWV, hWo, hWn, hW⟩ := RatSemi.uniform_patch (hA j) hVo hVn
    refine ⟨W, hWV.trans hVU, hWo, hWn, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hW
    · rcases hV k hk with h | h
      · exact Or.inl (hWV.trans h)
      · exact Or.inr (h.mono_left hWV)

theorem cost_regular_dense (r : ℕ) (hr : 0 < r) : Dense (regular (cost r hr)) := by
  rw [dense_iff_inter_open]
  intro U ho hn
  let L : Set (Vec r) := {v | v (Fin.last r) ≠ 0}
  have hL : IsOpen L := isOpen_ne_fun (continuous_apply (Fin.last r)) continuous_const
  have hUo : IsOpen ((Subtype.val : Targets r → Vec r) '' U) :=
    hL.isOpenMap_subtypeVal U ho
  have hUn : ((Subtype.val : Targets r → Vec r) '' U).Nonempty := hn.image _
  obtain ⟨V, hVU, hVo, ⟨v, hv⟩, hV⟩ :=
    common_patch (ambientStratum r) (ambientStratum_ratSemi r)
      (Finset.range r) ((Subtype.val : Targets r → Vec r) '' U) hUo hUn
  obtain ⟨x, hx, he⟩ := hVU hv
  subst v
  let j := cost r hr x
  have hj : j ∈ Finset.range r := Finset.mem_range.mpr
    (by have := cost_bound r hr x; omega)
  have ha : x.val ∈ ambientStratum r j := (ambientStratum_iff r hr j x).mpr rfl
  have hsub : V ⊆ ambientStratum r j := (hV j hj).resolve_right
    (fun hh => Set.disjoint_left.mp hh hv ha)
  let W : Set (Targets r) := Subtype.val ⁻¹' V
  have hWo : IsOpen W := hVo.preimage continuous_subtypeVal
  have hWs : W ⊆ stratum (cost r hr) j := by
    intro y hy
    exact (ambientStratum_iff r hr j y).mp (hsub hy)
  refine ⟨x, hx, ?_⟩
  apply Set.mem_iUnion.mpr
  exact ⟨j, interior_maximal hWs hWo hv⟩

def T (r : ℕ) (hr : 0 < r) := typical (cost r hr)
def leastTypical (r : ℕ) (hr : 0 < r) : ℕ := sInf (T r hr)
def tau (r : ℕ) (hr : 0 < r) : ℕ := sSup (T r hr)

theorem image_E_eq_exactOutputs (m r : ℕ) :
    (Subtype.val : Targets r → Vec r) '' E m r = AlgebraicBoundary.exactOutputs m r := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨h0, hp⟩
    exact ⟨⟨v, h0⟩, hp, rfl⟩

theorem interior_E_nonempty_iff_ambient (m r : ℕ) :
    (interior (E m r)).Nonempty ↔ (interior (AlgebraicBoundary.exactOutputs m r)).Nonempty := by
  let L : Set (Vec r) := {v | v (Fin.last r) ≠ 0}
  have hL : IsOpen L := isOpen_ne_fun (continuous_apply (Fin.last r)) continuous_const
  constructor
  · rintro ⟨x, hx⟩
    have ho : IsOpen ((Subtype.val : Targets r → Vec r) '' interior (E m r)) :=
      hL.isOpenMap_subtypeVal _ isOpen_interior
    have hsub : (Subtype.val : Targets r → Vec r) '' interior (E m r) ⊆
        AlgebraicBoundary.exactOutputs m r := by
      rw [← image_E_eq_exactOutputs]
      exact Set.image_mono interior_subset
    exact ⟨x.val, interior_maximal hsub ho ⟨x, hx, rfl⟩⟩
  · rintro ⟨v, hv⟩
    have hvE : v ∈ AlgebraicBoundary.exactOutputs m r := interior_subset hv
    let x : Targets r := ⟨v, hvE.1⟩
    let W : Set (Targets r) := Subtype.val ⁻¹' interior (AlgebraicBoundary.exactOutputs m r)
    have hWo : IsOpen W := isOpen_interior.preimage continuous_subtypeVal
    have hWs : W ⊆ E m r := fun y hy => (interior_subset hy).2
    exact ⟨x, interior_maximal hWs hWo hv⟩

/-- Proposition 6.2 (`TYPICAL-COST.md` §1 Eq. (1) & rational relation characterization, pp. 117–118). -/
theorem published_typical_endpoints (r : ℕ) (hr : 0 < r) :
    (T r hr).Finite ∧ (T r hr).Nonempty ∧
    ∃ a b : ℕ,
      IsLeast (T r hr) a ∧
      IsLeast {m : ℕ | (interior (E m r)).Nonempty} a ∧
      IsLeast {m : ℕ | AlgebraicBoundary.NoIdentity m r} a ∧
      IsGreatest (T r hr) b ∧
      IsLeast {m : ℕ | ¬ (H m r).Nonempty} b ∧
      IsLeast {m : ℕ | ∃ U : Set (Targets r), IsOpen U ∧ Dense U ∧ U ⊆ E m r} b := by
  obtain ⟨hf, hn, a, b, ha, ha_open, hb, hb_gap, hb_dense⟩ :=
    typical_endpoints (cost r hr) (r - 1) (cost_bound r hr) (cost_regular_dense r hr)
  have ha_open' : IsLeast {m : ℕ | (interior (E m r)).Nonempty} a := by
    simpa only [available_eq] using ha_open
  have ha_noid : IsLeast {m : ℕ | AlgebraicBoundary.NoIdentity m r} a := by
    have hset : {m : ℕ | AlgebraicBoundary.NoIdentity m r} =
        {m : ℕ | (interior (E m r)).Nonempty} := by
      ext m
      exact (actual_noIdentity_iff_open m r).trans (interior_E_nonempty_iff_ambient m r).symm
    rwa [hset]
  refine ⟨hf, hn, a, b, ha, ha_open', ha_noid, hb, ?_, ?_⟩
  · simpa only [H, available_eq] using hb_gap
  · simpa only [available_eq] using hb_dense

theorem tau_le_iff_dense (r : ℕ) (hr : 0 < r) (m : ℕ) :
    tau r hr ≤ m ↔ Dense (E m r) := by
  have hN := typical_nonempty (cost r hr) (cost_regular_dense r hr)
  have hbdd : BddAbove (T r hr) := ⟨r - 1, fun j ⟨x, hx⟩ => (interior_subset hx : cost r hr x = j) ▸ cost_bound r hr x⟩
  have hG : IsGreatest (T r hr) (tau r hr) := ⟨Nat.sSup_mem hN hbdd, fun _ h => le_csSup hbdd h⟩
  rw [← available_eq r hr m, available_dense_iff _ (cost_regular_dense r hr)]
  constructor
  · intro hm j hj
    exact (hG.2 hj).trans hm
  · intro hm
    exact hm (tau r hr) hG.1

theorem dense_iff_ambient (m r : ℕ) :
    Dense (E m r) ↔ AlgebraicBoundary.DenseAt m r := by
  constructor
  · intro hd v hv
    have h := hd (⟨v, hv⟩ : Targets r)
    rwa [closure_subtype, image_E_eq_exactOutputs] at h
  · intro hd x
    rw [closure_subtype, image_E_eq_exactOutputs]
    exact hd x.val x.property

theorem tau_le_iff_actual_dense (r : ℕ) (hr : 0 < r) (m : ℕ) :
    tau r hr ≤ m ↔ AlgebraicBoundary.DenseAt m r :=
  (tau_le_iff_dense r hr m).trans (dense_iff_ambient m r)

theorem positive_dense_max (m : ℕ) : 0 < AlgebraicBoundary.d m := by
  have h : Dense (E m 1) := by
    intro x
    apply subset_closure
    exact E_mono (show 1 - 1 ≤ m by omega) (target_horner 1 (by decide) x)
  have hg := AlgebraicBoundary.d_greatest m
  have hh : 1 ≤ AlgebraicBoundary.d m := hg.2 ((dense_iff_ambient m 1).mp h)
  omega

/-- Original degree maximum `d(m) = max {r : τ(r) ≤ m}` without any downward-closure hypothesis. -/
theorem published_degree_max (m : ℕ) :
    IsGreatest {r : ℕ | ∃ hr : 0 < r, tau r hr ≤ m} (AlgebraicBoundary.d m) := by
  have hg := AlgebraicBoundary.d_greatest m
  refine ⟨⟨positive_dense_max m, (tau_le_iff_actual_dense _ _ _).mpr hg.1⟩, ?_⟩
  rintro r ⟨hr, h⟩
  exact hg.2 ((tau_le_iff_actual_dense r hr m).mp h)

end
end Ch6Upper.TypicalCost
