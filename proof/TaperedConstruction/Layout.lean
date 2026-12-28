module

public import TaperedConstruction.Bounds

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction.Geometric
open Polynomial
noncomputable section

open Rows

/-- Take half the remaining chains at each depth and keep the last group whole. -/
def layout (M a h : ℕ) : ℕ → List Row
  | 0 => [⟨a,h,M,1⟩]
  | k+1 => ⟨a,h,M,2^k⟩ :: layout M (a+M*2^k) (h-1) k

theorem total (M a h k : ℕ) : mass 0 (layout M a h k) = M * 2^k := by
  induction k generalizing a h with
  | zero => simp [layout,mass,Row.count]
  | succ k ih =>
    rw [layout,mass,ih,pow_succ]
    simp [Row.count]
    ring

theorem depth_le {M a h k : ℕ} : ∀ u ∈ layout M a h k, u.depth ≤ h := by
  induction k generalizing a h with
  | zero => simp [layout]
  | succ k ih =>
    rw [layout,List.forall_mem_cons]
    exact ⟨le_rfl,fun u hu => (ih u hu).trans (Nat.sub_le _ _)⟩

theorem first_count {h t : ℕ} (M a k : ℕ) (ht : t ≤ h) :
    M * 2^k ≤ 2 * mass t (layout M a h k) := by
  cases k with
  | zero => simp [layout,mass,Row.count,ht];omega
  | succ k =>
    rw [layout,mass,ite_eq_left ht,Row.count,pow_succ]
    dsimp only
    ring_nf
    omega

theorem past {M a h k t : ℕ} (ht : h < t) : mass t (layout M a h k) = 0 := by
  induction k generalizing a h with
  | zero => simp [layout,mass,ht.not_ge]
  | succ k ih =>
    rw [layout,mass,ite_eq_right ht.not_ge,zero_add]
    exact ih (by omega)

theorem total_height {h k t : ℕ} (M a : ℕ) (hk : k ≤ h) (ht : h ≤ t) :
    height t (layout M a h k) = h * (M*2^k) + M := by
  induction k generalizing a h with
  | zero =>
    simp [layout,height,Row.count,min_eq_right ht]
    ring
  | succ k ih =>
    rw [layout,height,ih _ (by omega) (by omega),min_eq_right ht]
    simp only [Row.count]
    rw [pow_succ]
    have hh : h - 1 + 1 = h := by omega
    linarith only [congrArg (fun x => x*(M*2^k)) hh]

theorem cost_le {M a h s k : ℕ} (b : ℕ) (hh : h ≤ s) :
    cost b (layout M a h k) ≤ M*2^k + (k+1)*M + 2^k*(9*b) + (k+1)*(15*b+2*s+4) := by
  induction k generalizing a h with
  | zero =>
    simp only [layout,cost,Row.cost,Row.count,pow_zero]
    dsimp
    omega
  | succ k ih =>
    rw [layout,cost,Row.cost,Row.count,pow_succ]
    dsimp
    have hx := ih (a := a+M*2^k) (h := h-1) (by omega)
    linarith

def scheme (M s k : ℕ) (hm : 0 < M) : Widths where
  w t := mass t (layout M 0 s k)
  taper := mass_antitone _
  positive := by rw [total]; positivity

variable {M s k : ℕ} (hm : 0 < M)

theorem scheme_initial : (scheme M s k hm).w 0 = M*2^k := total _ _ _ _

theorem scheme_height (hk : k ≤ s) : (scheme M s k hm).N s = s * (M*2^k) + M :=
  (height_eq (p := scheme M s k hm) (l := layout M 0 s k) (fun _ => rfl) _).trans
    (total_height M _ hk le_rfl)

theorem half {t : ℕ} (ht : t ≤ s) :
    (scheme M s k hm).w 0 ≤ 2*(scheme M s k hm).w t := by
  rw [scheme_initial]
  exact first_count M _ _ ht
end
end MultiplicationBudget.TaperedConstruction.Geometric
