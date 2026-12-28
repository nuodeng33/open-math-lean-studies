module
public import Ch6Upper.TypicalCostActual
public import Spectra.Extension

/-! A one-step cost window on the actual leading-coefficient target space.
The indicator concerns the complement of the closure of the entire image. -/
@[expose] public section

namespace Ch6Upper.TypicalCost
open Set MultiplicationBudget AlgebraicBoundary
open scoped Classical
noncomputable section

def gapBit (m r : ℕ) : ℕ := if (H m r).Nonempty then 1 else 0

def ExtraProduct (m r : ℕ) (hr : 0 < r) : Prop :=
  leastTypical r hr = m ∧ tau r hr = m + gapBit m r ∧
  H m r = interior {x : Targets r | cost r hr x = m + 1}

theorem mem_of_universal {n r : ℕ} (hall : Spectra.Universal n r)
    (x : Targets r) : x ∈ E n r := by
  obtain ⟨p, _, hd, he⟩ := OneHole.realize x.val x.property
  exact ⟨p, n, le_rfl, hall p hd, hd, he⟩

theorem full_cost_stratum {m r : ℕ} (hr : 0 < r)
    (hall : Spectra.Universal (m + 1) r) :
    H m r = interior {x : Targets r | cost r hr x = m + 1} := by
  have he : (E m r)ᶜ = {x : Targets r | cost r hr x = m + 1} := by
    ext x
    change (x ∉ E m r) ↔ cost r hr x = m + 1
    have hle := (cost_le_iff r hr x (m + 1)).mpr (mem_of_universal hall x)
    rw [← cost_le_iff r hr x m]
    omega
  rw [H, ← he, interior_compl]

theorem extra_product_of_boundary {m r : ℕ} (hr : 0 < r)
    (hprev : D (m - 1) < r) (hop : (interior (E m r)).Nonempty)
    (hall : Spectra.Universal (m + 1) r) :
    ExtraProduct m r hr := by
  obtain ⟨_, _, a, b, ha, haOpen, _, hb, hbGap, _⟩ := published_typical_endpoints r hr
  have haeq : a = m := by
    refine le_antisymm (haOpen.2 hop) ?_
    by_contra! h
    have hmono : E a r ⊆ E (m - 1) r := E_mono (by omega)
    have hn : (interior (E (m - 1) r)).Nonempty :=
      Set.Nonempty.mono (interior_mono hmono) haOpen.1
    have hni : NoIdentity (m - 1) r :=
      (actual_noIdentity_iff_open (m - 1) r).mpr
        ((interior_E_nonempty_iff_ambient (m - 1) r).mp hn)
    exact (not_le.mpr hprev) ((D_greatest (m - 1)).2 hni)
  have hbmin : m ≤ b := haeq ▸ ha.2 hb.1
  have hbmax : b ≤ m + 1 := by
    apply hbGap.2
    rintro ⟨x, hx⟩
    exact hx (subset_closure (mem_of_universal hall x))
  refine ⟨ha.csInf_eq.trans haeq, hb.csSup_eq.trans ?_, full_cost_stratum hr hall⟩
  by_cases h : (H m r).Nonempty
  · have hne : b ≠ m := by
      intro hbm
      exact hbGap.1 (hbm.symm ▸ h)
    rw [gapBit, ite_eq_left h]
    omega
  · have hu : b ≤ m := hbGap.2 h
    rw [gapBit, ite_eq_right h]
    omega

#print axioms full_cost_stratum
#print axioms extra_product_of_boundary
end
end Ch6Upper.TypicalCost
