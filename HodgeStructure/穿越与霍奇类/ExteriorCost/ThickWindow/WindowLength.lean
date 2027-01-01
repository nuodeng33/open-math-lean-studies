import WindowCount

namespace ThickWindow

def amount (m b e : ℕ) := min (min e (m-e)) (min b (m-b))

theorem piece (m b e : ℕ) (hb : b ≤ m) :
    min b e - (b - (m-e)) ≥ amount m b e := by
  unfold amount
  omega

theorem layers (m e n : ℕ) :
    tot (fun i => box (i+1) (m-i) e) n = min (min e (m-e)) n := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [tot, ih]
    unfold box
    split <;> omega

theorem swap (f : ℕ → ℕ → ℕ) (r n : ℕ) :
    tot (fun i => tot (fun j => f i j) n) r =
    tot (fun j => tot (fun i => f i j) r) n := by
  induction n with
  | zero =>
    have h (s : ℕ) : tot (fun _ => 0) s = 0 := by
      induction s <;> simp_all [tot]
    simp [tot,h]
  | succ n ih =>
    simp only [tot]
    rw [tot_add, ih]

theorem lower {e : ℕ → ℕ} {r m n : ℕ} (hh : Hits e r m n)
    (hn : 2 ≤ n) (b : ℕ) :
    tot (fun i => (m-2*i-1)/(n-1)) (min b (m-b)) ≤
      tot (fun j => amount m b (e j)) r := by
  have h : ∀ j, amount m b (e j) =
      tot (fun i => box (i+1) (m-i) (e j)) (min b (m-b)) :=
        fun j => (layers m (e j) _).symm
  simp_rw [h]
  rw [swap (fun j i => box (i+1) (m-i) (e j))]
  apply tot_le
  intro i hi
  exact row_count hh hn i (by omega)

theorem without_floor (m n l : ℕ) (hl : 2*l ≤ m) (hn : 2 ≤ n) :
    l*(m-l) ≤ (n-1)*(tot (fun i => (m-2*i-1)/(n-1)) l + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : m-2*l-1 ≤ (n-1)*((m-2*l-1)/(n-1)+1) := by
      have hm := Nat.mod_lt (m-2*l-1) (show 0 < n-1 by omega)
      have h := Nat.mod_add_div (m-2*l-1) (n-1)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hi := Nat.add_le_add (ih (by omega)) hp
    have hx : l*(m-l) + (m-2*l-1) = (l+1)*(m-(l+1)) := by
      rw [Nat.add_mul, Nat.one_mul]
      rw [show m-l = m-(l+1)+1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    rw [hx, ← Nat.mul_add] at hi
    rw [tot]
    exact le_trans hi (Nat.mul_le_mul_left _ (by omega))

theorem thickness {e : ℕ → ℕ} {r m n : ℕ} (hh : Hits e r m n)
    (hn : 2 ≤ n) (b : ℕ) (hb : b ≤ m) (size : ℕ)
    (bound : tot (fun j => min b (e j) - (b - (m-e j))) r ≤ size) :
    b*(m-b) ≤ (n-1)*(size + min b (m-b)) := by
  let l := min b (m-b)
  have h1 := without_floor m n l (by unfold l; omega) hn
  have h2 : tot (fun j => amount m b (e j)) r ≤ size :=
    le_trans (tot_le _ _ _ (fun j _ => piece m b (e j) hb)) bound
  have h3 := h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    ((lower hh hn b).trans h2) l))
  have he : b*(m-b) = l*(m-l) := by
    unfold l
    rcases le_total b (m-b) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Nat.sub_sub_self hb, Nat.mul_comm]
  rw [he]
  exact h3

end ThickWindow
