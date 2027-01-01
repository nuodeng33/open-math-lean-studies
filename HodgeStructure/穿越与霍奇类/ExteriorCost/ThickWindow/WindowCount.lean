import WindowDiagram
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace ThickWindow

def tot (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tot f n+f n

theorem tot_add (f g : ℕ → ℕ) (n : ℕ) :
    tot (fun i => f i + g i) n = tot f n + tot g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tot]
    rw [ih]
    omega

theorem tot_le (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, f i ≤ g i) : tot f n ≤ tot g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem positive (f : ℕ → ℕ) {r i : ℕ} (hi : i < r) (hp : 0 < f i) :
    0 < tot f r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [tot]
    by_cases he : i = r
    · subst i
      omega
    · have := ih (by omega)
      omega

def box (x y a : ℕ) := if x ≤ a ∧ a < y then 1 else 0

theorem cut_box (x y z a : ℕ) (h : x ≤ y) (h' : y ≤ z) :
    box x z a = box x y a + box y z a := by
  unfold box
  split_ifs <;> omega

def Hits (e : ℕ → ℕ) (r m n : ℕ) :=
   ∀ u, u+n ≤ m → ∃ i < r, u < e i ∧ e i < u+n

def num (e : ℕ → ℕ) (r x y : ℕ) :=
    tot (fun i => box x y (e i)) r

theorem blocks {e : ℕ → ℕ} {r m n : ℕ} (hh : Hits e r m n)
    (hn : 2 ≤ n) (u k : ℕ) (hu : u+1+k*(n-1) ≤ m) :
    k ≤ num e r (u+1) (u+1+k*(n-1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_mul] at hu ⊢
    obtain ⟨i,hi,hl,hr⟩ := hh (u+k*(n-1)) (by omega)
    let y := u+1+k*(n-1)
    let z := u+1+(k*(n-1)+(n-1))
    have hy : u+1 ≤ y := by unfold y; omega
    have hz : y ≤ z := by unfold y z; omega
    have hp : 0 < num e r y z := by
      apply positive _ hi
      unfold y z box
      split <;> omega
    have hmid : num e r (u+1) z =
        num e r (u+1) y + num e r y z := by
      unfold num
      simp_rw [fun i => cut_box (u+1) y z (e i) hy hz]
      exact tot_add _ _ _
    change k+1 ≤ num e r (u+1) z
    rw [hmid]
    exact Nat.add_le_add (ih (by omega)) hp

theorem row_count {e : ℕ → ℕ} {r m n : ℕ} (hh : Hits e r m n)
    (hn : 2 ≤ n) (u : ℕ) (hu : 2*u < m) :
    (m-2*u-1)/(n-1) ≤ num e r (u+1) (m-u) := by
  let k := (m-2*u-1)/(n-1)
  have hs : k * (n-1) ≤ m-2*u-1 := Nat.div_mul_le_self _ _
  have hb := blocks hh hn u k (by omega)
  apply Nat.le_trans hb
  apply tot_le
  intro i _
  unfold box
  split_ifs <;> omega

end ThickWindow
