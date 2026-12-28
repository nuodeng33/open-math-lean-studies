module

public import StructureCompetition.Spacing.Grid
public import StructureCompetition.Spacing.Profile

/-!
# Mass bounds on edges, prefixes and suffixes

Bounds use the k scale of the budget even for menus with fewer than
k positions. The two boundary intervals enter on the same footing.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

def MassBound (k : ℕ) (g : ℝ → ℝ) (δ : ℝ) (m : Menu) : Prop :=
  ∀ i ≤ m.r, (k:ℝ) * (cumulative g (m.node (i+1)) - cumulative g (m.node i)) ≤ 1+δ

variable {P : Problem} {c : ℝ} {g : ℝ → ℝ} {δ : ℝ} {k : ℕ} {m : Menu}

/-- A local threshold law and bounded scaled gaps give an upper
mass estimate uniform over all admissible sublevel menus. -/
theorem eventually_massBound (hc : Confined P) (hg : Positive g) (hl : ThresholdLaw P c g)
    (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ M : Menu, P.Valid N M → P.value N M ≤ c →
      MassBound (P.k N) g δ M := by
  obtain ⟨B, hB, he⟩ := hc c
  obtain ⟨a, _, ha, _, hb⟩ := hg.bounds
  filter_upwards [he, hl B hB (δ*a) (by positivity)] with N hN hstep M hm hv i hi
  have hx := M.node_mem (by omega : i ≤ M.r+1)
  have hy := M.node_mem (by omega : i+1 ≤ M.r+1)
  rcases (M.ordered i hi).eq_or_lt with heq|hlt
  · rw [heq, sub_self, mul_zero]
    linarith
  obtain ⟨z, hz, hz', heq⟩ := hg.mean hx hy hlt.le
  have law := (hstep _ _ _ (P.edge_of_valid N M hm hi) hlt (hN M hm hv i hi) z hz).1
    ((P.edgeCost_le N M hi).trans hv)
  apply (mul_le_mul_iff_of_pos_right (hg.pos _ hz')).mp
  rw [mul_assoc, heq, add_mul, one_mul]
  exact law.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb _ hz').1 hδ.le))

namespace MassBound

variable (h : MassBound k g δ m)
include h

theorem segment {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m.r+1) :
    (k:ℝ) * (cumulative g (m.node j) - cumulative g (m.node i)) ≤
      ((j:ℝ) - i) * (1+δ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    push_cast
    linarith [ih (by omega), h j (by omega)]

theorem whole :
    (k:ℝ)*total g ≤ ((m.r:ℝ)+1)*(1+δ) := by
  have hh := h.segment (Nat.zero_le _) (le_refl (m.r+1))
  rw [m.left, m.right, cumulative_zero] at hh
  simpa only [total, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero] using hh

theorem prefix_suffix (hg : Positive g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (k:ℝ) * cumulative g x ≤ ((m.countLE x:ℝ)+1) * (1+δ) ∧
    (k:ℝ) * (total g - cumulative g x) ≤
      ((m.r:ℝ) - (m.countLE x:ℝ) + 1) * (1+δ) := by
  have hj := m.countLE_le x
  obtain ⟨hl, hu⟩ := m.countLE_bracket hx
  have h1 := h.segment (Nat.zero_le _) (Nat.succ_le_succ hj)
  have h2 := h.segment (hj.trans (Nat.le_succ _)) (le_refl (m.r+1))
  rw [m.left, cumulative_zero] at h1
  rw [m.right] at h2
  push_cast at h1 h2
  have h₁ := mul_le_mul_of_nonneg_left
    (hg.strict.monotoneOn hx (m.node_mem (Nat.succ_le_succ hj)) hu) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have h₂ := mul_le_mul_of_nonneg_left
    (hg.strict.monotoneOn (m.node_mem (hj.trans (Nat.le_succ _))) hx hl)
      (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  unfold total
  constructor <;> linarith

end MassBound

theorem eventually_above (hf : Fine P) (hc : Confined P)
    (hg : Positive g) (hl : ThresholdLaw P c g) (ht : 1 < total g) :
    ∀ᶠ N in atTop, ∀ M : Menu, P.Valid N M → c < P.value N M := by
  let d := (total g - 1)/2
  have hd : 0 < d := by unfold d; linarith
  filter_upwards [eventually_massBound hc hg hl hd, hf.large d hd (1+d)] with N hN he M hm
  by_contra! hle
  have h := (hN M hm hle).whole
  have hmk : (M.r:ℝ) ≤ P.k N := by exact_mod_cast hm.2.1
  have h' := mul_le_mul_of_nonneg_right hmk hd.le
  unfold d at *
  linarith

end StructureCompetition.Spacing
