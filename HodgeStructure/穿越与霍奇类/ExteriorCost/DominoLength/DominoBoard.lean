import WindowCompare

namespace DominoLength

open ThickWindow

/-- Rows and columns are numbered starting at zero. The label is their sum plus one. -/
def board (f : ℕ → ℕ) (b d : ℕ) := tot (fun x => tot (fun y => f (x+y+1)) d) b
def weights (e : ℕ → ℕ) (r j : ℕ) := tot (fun i => if j = e i then 1 else 0) r

theorem row_letter (x d h : ℕ) :
    tot (fun y => if x+y+1 = h then 1 else 0) d = box (x+1) (x+1+d) h := by
  induction d with
  | zero =>
    rw [tot]
    unfold box
    split <;> omega
  | succ d ih =>
    rw [tot, ih]
    unfold box
    split_ifs <;> omega

theorem col_letter (b d h : ℕ) :
    tot (fun x => box (x+1) (x+1+d) h) b = min h b - min (h-d) b := by
  induction b with
  | zero => simp [tot]
  | succ b ih =>
    rw [tot, ih]
    unfold box
    split <;> omega

theorem letter (b d h : ℕ) :
    board (fun j => if j = h then 1 else 0) b d = amount (b+d) b h := by
  unfold board amount
  simp_rw [row_letter]
  rw [col_letter]
  omega

theorem board_add (f g : ℕ → ℕ) (b d : ℕ) :
    board (fun j => f j + g j) b d = board f b d + board g b d := by
  unfold board
  simp_rw [tot_add]

theorem balance (e : ℕ → ℕ) (r b d : ℕ) :
    board (weights e r) b d = tot (fun i => amount (b+d) b (e i)) r := by
  induction r with
  | zero =>
    have h (k : ℕ) : tot (fun _ => 0) k = 0 := by
      induction k <;> simp_all [tot]
    simp [board, weights, tot, h]
  | succ r ih =>
    change board (fun j => weights e r j + (if j=e r then 1 else 0)) b d = _
    rw [board_add, letter, ih, tot]

theorem neighbours {e : ℕ → ℕ} {r m : ℕ} (hh : Hits e r m 3) (u : ℕ)
    (hu : u+3 ≤ m) : 1 ≤ weights e r (u+1) + weights e r (u+2) := by
  obtain ⟨i,hi,h1,h2⟩ := hh u hu
  unfold weights
  rw [← tot_add]
  apply positive _ hi
  split_ifs <;> omega

end DominoLength
