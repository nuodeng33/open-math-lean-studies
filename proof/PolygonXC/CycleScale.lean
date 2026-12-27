module

public import PolygonXC.CyclePath
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Duplicate

/-! Feasible positive row weights from bounded-length path minimization. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC.Cycle

variable {ι : Type*}

/-- A path with no prescribed destination. Stopping immediately costs one. -/
def walk (C : ι → ι → ℝ) (s : ι) (l : List ι) : ℝ :=
  match l with
  | [] => 1
  | a :: r => C s a * walk C a r

variable {C : ι → ι → ℝ}

theorem walk_pos (hp : ∀ i j, 0 < C i j) (s : ι) (l : List ι) : 0 < walk C s l := by
  induction l generalizing s with
  | nil => exact zero_lt_one
  | cons b l ih => exact mul_pos (hp s b) (ih b)

theorem walk_append (C : ι → ι → ℝ) (s : ι) (p : List ι) (a : ι) (r : List ι) :
    walk C s (p ++ a :: r) = cost C s p a * walk C a r := by
  induction p generalizing s with
  | nil => rfl
  | cons b p ih => rw [List.cons_append, walk, ih, cost_cons, mul_assoc]

/-- Remove repetitions without increasing cost. The fixed initial point need
    not be excluded from the list, so its length is at most the cardinality. -/
theorem simple_walk (hp : ∀ i j, 0 < C i j)
    (hc : ∀ i (l : List ι), 1 ≤ cost C i l i) (s : ι) (l : List ι) :
    ∃ p : List ι, p.Nodup ∧ walk C s p ≤ walk C s l := by
  induction l generalizing s with
  | nil => exact ⟨[], List.nodup_nil, le_rfl⟩
  | cons a l ih =>
    obtain ⟨p, hn, hle⟩ := ih a
    by_cases ha : a ∈ p
    · obtain ⟨q, r, he⟩ := List.append_of_mem ha
      subst p
      rw [walk_append] at hle
      have hr : walk C a r ≤ walk C a l :=
        (le_mul_of_one_le_left (walk_pos hp a r).le (hc a q)).trans hle
      exact ⟨a :: r, hn.of_append_right, mul_le_mul_of_nonneg_left hr (hp s a).le⟩
    · exact ⟨a :: p, List.nodup_cons.mpr ⟨ha, hn⟩, mul_le_mul_of_nonneg_left hle (hp s a).le⟩

variable [Fintype ι]

/-- A finite-horizon minimum, with diagonal cost one to permit stopping. -/
theorem best_walk (hp : ∀ i j, 0 < C i j) (hd : ∀ i, C i i = 1)
    (n : ℕ) (s : ι) :
    ∃ p : List ι, ∀ l : List ι, l.length ≤ n → walk C s p ≤ walk C s l := by
  induction n generalizing s with
  | zero =>
    refine ⟨[], fun l hl => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)]
  | succ n ih =>
    choose p h using ih
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun i => C s i * walk C i (p i)) ⟨s, Finset.mem_univ s⟩
    refine ⟨a :: p a, fun l hl => ?_⟩
    cases l with
    | nil =>
      have hstop := ha s (Finset.mem_univ s)
      rw [hd, one_mul] at hstop
      exact hstop.trans (h s [] (Nat.zero_le _))
    | cons b l =>
      exact (ha b (Finset.mem_univ b)).trans
        (mul_le_mul_of_nonneg_left (h b l (Nat.le_of_succ_le_succ hl)) (hp s b).le)

/-- Every finite positive matrix with unit diagonal and no closed path of
    product below one admits simultaneous positive row weights. -/
theorem scale_of_cost (C : ι → ι → ℝ) (hp : ∀ i j, 0 < C i j)
    (hd : ∀ i, C i i = 1) (hc : ∀ i (l : List ι), 1 ≤ cost C i l i) :
    ∃ α : ι → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
  choose p h using best_walk hp hd (Fintype.card ι)
  refine ⟨fun i => walk C i (p i), fun i => walk_pos hp i (p i), ?_⟩
  intro i j
  obtain ⟨r, hr, hle⟩ := simple_walk hp hc i (j :: p j)
  exact (h i r hr.length_le_card).trans hle

end PolygonXC.Cycle
