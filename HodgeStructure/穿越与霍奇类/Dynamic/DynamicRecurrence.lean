import DynamicHankel
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

open BoundaryGram

def pad (m : ℕ) (u : Icc 1 m → ℝ) : Stream :=
  fun k => if h : k+1 ∈ Icc 1 m then u ⟨k+1,h⟩ else 0

theorem pad_eq (y : Stream) (m k : ℕ) (hk : k < m) :
    pad m (observed y (Icc 1 m)) k = y k := by
  rw [pad,dite_eq_left (mem_Icc.mpr ⟨by omega,hk⟩)]
  rfl

theorem fit_pad (s : ℕ) (y : Stream) (a : ℕ → ℝ) :
    Fits s (pad (2*s) (observed y (Icc 1 (2*s)))) a ↔ Fits s y a := by
  have h (k : ℕ) (hk : k < s) :
      (∑ i ∈ range s, a i * pad (2*s) (observed y (Icc 1 (2*s))) (k+i)) =
        ∑ i ∈ range s, a i * y (k+i) := by
    apply sum_congr rfl
    intro i hi
    exact congrArg (a i * ·) (pad_eq _ _ _ (by have := mem_range.mp hi;omega))
  constructor <;> intro hh k hk <;> specialize hh k hk
  · rwa [pad_eq _ _ _ (by omega),h k hk] at hh
  rwa [pad_eq _ _ _ (by omega),h k hk]

/-- Choice of a solution to a *finite* s by s linear system.
The result below is independent of the solution selected. -/
def solution (s : ℕ) (u : Icc 1 (2*s) → ℝ) : ℕ → ℝ :=
  if h : ∃ a, Fits s (pad (2*s) u) a then h.choose else 0

def forward (s : ℕ) (u : Icc 1 (2*s) → ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < s then pad (2*s) u k
  else ∑ i : Fin s, a i.val * forward s u a (k-s+i.val)
termination_by k
decreasing_by omega

theorem propagate (v : Signal s) (y : Stream) (hy : ∀ k, y k = v.value (k+1))
    (a : ℕ → ℝ) (ha : Fits s y a) (k : ℕ) :
    forward s (observed y (Icc 1 (2*s))) a k = y k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [forward]
    split
    · exact pad_eq _ _ _ (by omega)
    have eq := hankel_any v y hy a ha (k-s)
    rw [Nat.sub_add_cancel (by omega),← Fin.sum_univ_eq_sum_range] at eq
    exact (sum_congr rfl fun i _ => congrArg (a i.val * ·)
      (ih (k-s+i.val) (by omega))).trans eq.symm

def directRule (s n : ℕ) (R : ℝ) (u : Icc 1 (2*s) → ℝ) : ℝ :=
  ∑ j ∈ range n, (R^(j+1))^2 * forward s u (solution s u) j

/-- An alternative to selecting any compatible signal. Only linear
equations followed by a finite recurrence are needed. -/
theorem recurrence_exact {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ)
    (c : X → ℝ) (hs : (entries z).card ≤ s) (n : ℕ) (R : ℝ) :
    directRule s n R (probes z c (Icc 1 (2*s))) = score z c R n := by
  obtain ⟨w,hw⟩ := sum_modes z c 0 (mem_entries z)
  let v : Signal s := ⟨entries z,notMem_erase _ _,hs,w⟩
  let y := moment z c 0
  have hy : ∀ k, y k = v.value (k+1) := hw
  obtain ⟨a,ha⟩ := hankel_exists v y hy
  let u := observed y (Icc 1 (2*s))
  have he : ∃ b, Fits s (pad (2*s) u) b := ⟨a,(fit_pad s y a).mpr ha⟩
  have hf : Fits s y (solution s u) := by
    rw [solution,dite_eq_left he]
    exact (fit_pad s y _).mp he.choose_spec
  exact sum_congr rfl fun j _ => congrArg ((R^(j+1))^2 * ·) (propagate v y hy _ hf j)

/-- For long horizons we can use a single exact recurrence, even
when the true number of active frequencies is strictly below s. -/
theorem explicit_decoder (s n : ℕ) (R : ℝ) : Decodes s n R (Icc 1 (min n (2*s))) := by
  rcases le_or_gt n (2*s) with h|h
  · rw [min_eq_left h]
    exact decode_direct (Subset.rfl)
  rw [min_eq_right h.le]
  exact ⟨directRule s n R,fun z c _ hs => recurrence_exact z c hs n R⟩

end ScalarDecision
end
