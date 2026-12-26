module

public import TensorFrontiers.TR19.Extension.Lift
public import TensorFrontiers.TR19.Extension.Permutation

/-!
# Iterated extensions with freely chosen target modes

The target of each multiplication may be any existing tensor mode. In
particular, different new factors can use different target modes, and
several new factors can all use the same one. No associativity of the
underlying multiplications is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

variable {d : ℕ}

/-- An orthogonal multiplication can act on an arbitrary existing mode. -/
theorem tau_extension_at (n : Fin d → ℕ) (a : ℕ) (hn : ∀ i, 0 < n i) (ha : 0 < a)
    (i : Fin d) (h : OrthMul a (n i)) :
    tau (prepend a n) = tau n / Real.sqrt a := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨m,hm⟩ := ModePermutation.first n i
    have hp := hm.positive hn
    have htail : ∀ j, 0 < m j := fun j => hp j.succ
    rw [(hm.prepend_left a).tau_eq (prepend_pos ha hn), hm.tau_eq hn]
    exact tau_extension m a (n i) ha (hn i) htail h

/-- A list of extra mode sizes, in the indicated order, followed by the old format. -/
def prependMany : (L : List ℕ) → (Fin d → ℕ) → Fin (d + L.length) → ℕ
  | [], n => n
  | a :: L, n => prepend a (prependMany L n)

theorem prependMany_pos (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (L : List ℕ)
    (hL : ∀ a ∈ L, 0 < a) : ∀ i, 0 < prependMany L n i := by
  induction L with
  | nil => exact hn
  | cons a L ih =>
    exact prepend_pos (hL a (by simp)) (ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)))

namespace Extension

/-- Read the new list from right to left. Each step may use any mode
already present, including an earlier extension. -/
def Allowed (n : Fin d → ℕ) : List ℕ → Prop
  | [] => True
  | a :: L => Allowed n L ∧ 0 < a ∧ ∃ i, OrthMul a (prependMany L n i)

theorem Allowed.positive {n : Fin d → ℕ} {L : List ℕ} (h : Allowed n L) :
    ∀ a ∈ L, 0 < a := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [Allowed] at h
    exact List.forall_mem_cons.mpr ⟨h.2.1, ih h.1⟩

private theorem old_axis (n : Fin d → ℕ) (L : List ℕ) (i : Fin d) :
    ∃ j, prependMany L n j = n i := by
  induction L with
  | nil => exact ⟨i,rfl⟩
  | cons a L ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j.succ,hj⟩

theorem Allowed.of_targets {n : Fin d → ℕ} {L : List ℕ}
    (h : ∀ a ∈ L, 0 < a ∧ ∃ i, OrthMul a (n i)) : Allowed n L := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    obtain ⟨ha, i,hi⟩ := h a (by simp)
    obtain ⟨j,hj⟩ := old_axis n L i
    rw [Allowed]
    refine ⟨ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), ha, j, ?_⟩
    rwa [hj]

private theorem sqrt_prod_cons (a : ℕ) (L : List ℕ) (t : ℝ) :
    t / Real.sqrt ((a :: L).prod : ℝ) = t / Real.sqrt (L.prod : ℝ) / Real.sqrt a := by
  rw [List.prod_cons, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

end Extension

open Extension

theorem tau_prepend_many_lower (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (L : List ℕ)
    (hL : ∀ a ∈ L, 0 < a) :
    tau n / Real.sqrt (L.prod : ℝ) ≤ tau (prependMany L n) := by
  induction L with
  | nil => simp [prependMany]
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.forall_mem_cons.mp hL
    rw [sqrt_prod_cons, prependMany]
    exact (div_le_div_of_nonneg_right (ih hL) (Real.sqrt_nonneg _)).trans
      (tau_prepend_lower _ _ ha (prependMany_pos n hn L hL))

/-- Every admissible step attains the slicing bound. -/
theorem tau_prepend_many (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (L : List ℕ)
    (h : Allowed n L) :
    tau (prependMany L n) = tau n / Real.sqrt (L.prod : ℝ) := by
  induction L with
  | nil => simp [prependMany]
  | cons a L ih =>
    rw [Allowed] at h
    obtain ⟨hl,ha,i,hi⟩ := h
    rw [prependMany, tau_extension_at _ a (prependMany_pos n hn L hl.positive) ha i hi,
      ih hl, sqrt_prod_cons]

/-- All new factors may use the same target, or each may choose a different one. -/
theorem tau_prefix_of_le_rho (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (L : List ℕ)
    (h : ∀ a ∈ L, 0 < a ∧ ∃ i, a ≤ rho (n i)) :
    tau (prependMany L n) = tau n / Real.sqrt (L.prod : ℝ) := by
  apply tau_prepend_many n hn L
  apply Allowed.of_targets
  intro a ha
  obtain ⟨ha',i,hi⟩ := h a ha
  exact ⟨ha',i,orthMul_of_le_rho a (n i) (hn i) hi⟩

end TensorFrontiers.TR19
