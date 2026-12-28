import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

abbrev Seq := ℕ → ℕ

def tilted (d : Seq) (r : ℝ) (i : ℕ) := (d i:ℝ) - r*i

def level (w : Seq) (r : ℝ) (i : ℕ) := (w i:ℝ) + r*i

def Record (d : Seq) (r : ℝ) (n : ℕ) : Prop :=
  0 < tilted d r n ∧ ∀ j, j < n → tilted d r j < tilted d r n

/-- At every active shift the coefficient recurrence has a competing term.
The exceptional indices for each fixed shift are allowed to be arbitrary. -/
def Balance (d w : Seq) (S : Set ℕ) : Prop :=
  ∀ l ∈ S, ∃ N : ℕ, ∀ n ≥ N, 0 < d n →
    ∃ i ∈ S, i ≠ l ∧ i ≤ n+l ∧ d n + w i ≤ d (n+l-i) + w l

structure Ceiling (d : Seq) (v : ℝ) : Prop where
  pos : 0 < v
  cap : ∀ n, (d n:ℝ) ≤ v*n
  high : ∀ r, 0 < r → r < v → ∀ T : ℝ, ∃ n, T < tilted d r n

theorem large_mul {r : ℝ} (h : 0 < r) (B : ℝ) : ∃ n : ℕ, B < r*n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/r)
  exact ⟨n,(div_lt_iff₀' h).mp hn⟩

variable {d w : Seq} {v r : ℝ}

def rates (d : Seq) := Set.range fun n : ℕ => (d n:ℝ)/(n:ℝ)

/-- A single positive pole, a linear upper bound and absence of a
maximizing positive coefficient imply the hypotheses on the slope. -/
theorem ceiling_exists (hz : d 0 = 0) (hb : ∃ B : ℝ, ∀ n, (d n:ℝ) ≤ B*n)
    (hp : ∃ n, 0 < d n)
    (hi : ∀ n : ℕ, 0 < d n → ∃ m : ℕ, d n*m < d m*n) :
    Ceiling d (sSup (rates d)) := by
  obtain ⟨D,hD⟩ := hb
  have hq : BddAbove (rates d) := by
    refine ⟨max D 0,?_⟩
    rintro _ ⟨i,rfl⟩
    dsimp
    rcases i.eq_zero_or_pos with he|he
    · simp [he]
    exact ((div_le_iff₀ (Nat.cast_pos.mpr he)).mpr (hD i)).trans (le_max_left _ _)
  let v := sSup (rates d)
  have lt (n : ℕ) (hn : 0 < d n) : (d n:ℝ)/n < v := by
    obtain ⟨m,hm⟩ := hi n hn
    have h1 : 0 < n := Nat.pos_of_ne_zero (fun h => by rw [h,hz] at hn;omega)
    have h2 : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h,hz] at hm;simp at hm)
    apply lt_of_lt_of_le _ (le_csSup hq (show (d m:ℝ)/m ∈ rates d from ⟨m,rfl⟩))
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)]
    exact_mod_cast hm
  obtain ⟨a,ha⟩ := hp
  have hpos : 0 < v := lt_of_le_of_lt (by positivity) (lt a ha)
  have hlt (n : ℕ) : (d n:ℝ)/n < v := by
    rcases (d n).eq_zero_or_pos with hn|hn
    · simpa [hn] using hpos
    exact lt _ hn
  refine ⟨hpos,?_,?_⟩
  · intro n
    rcases n.eq_zero_or_pos with hn|hn
    · simp [hn,hz]
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp (hlt n)).le
  intro r hr hrv T
  obtain ⟨s,hrs,hsv⟩ := exists_between hrv
  obtain ⟨N,hN⟩ := large_mul (sub_pos.mpr hrs) T
  obtain ⟨m,_,hm⟩ := (range (N+1)).exists_max_image (fun i => (d i:ℝ)/i)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hh := max_lt hsv (hlt m)
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_lt_csSup
    (show (rates d).Nonempty from ⟨_,⟨a,rfl⟩⟩) hh
  have hnn : N < n := by
    by_contra! h
    exact (lt_of_le_of_lt (le_max_right _ _) hn).not_ge (hm n (mem_range.mpr (by omega)))
  have hns : s*n < (d n:ℝ) :=
    (lt_div_iff₀ (Nat.cast_pos.mpr (show 0 < n by omega))).mp
      (lt_of_le_of_lt (le_max_left _ _) hn)
  have hg := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hnn) (sub_pos.mpr hrs)
  refine ⟨n,?_⟩
  unfold tilted
  linarith

theorem Ceiling.record (h : Ceiling d v) (hr : 0 < r) (hrv : r < v) (N : ℕ) :
    ∃ n ≥ N, Record d r n := by
  obtain ⟨m,_,hm⟩ := (range (N+1)).exists_max_image (tilted d r)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have he := h.high r hr hrv (max 0 (tilted d r m))
  let n := Nat.find he
  have hn : max 0 (tilted d r m) < tilted d r n := Nat.find_spec he
  refine ⟨n,?_,lt_of_le_of_lt (le_max_left _ _) hn,?_⟩
  · by_contra! hn'
    exact (lt_of_le_of_lt (le_max_right _ _) hn).not_ge (hm n (mem_range.mpr (by omega)))
  · intro j hj
    exact lt_of_le_of_lt (not_lt.mp (Nat.find_min he hj)) hn

end PoleSequence
end
