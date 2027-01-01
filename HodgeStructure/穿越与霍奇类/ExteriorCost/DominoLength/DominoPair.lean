import DominoBoard

namespace DominoLength

open ThickWindow

def Fits (f : ℕ → ℕ) (b d : ℕ) :=
  ∀ u, u+3 ≤ b+d → 1 ≤ f (u+1) + f (u+2)
def Flat (f : ℕ → ℕ) (b d : ℕ) :=
  f 1 = 0 ∧ ∀ u, u+3 ≤ b+d → f (u+1) + f (u+2) = 1

theorem empty (f : ℕ → ℕ) (d : ℕ) : board f 0 d = 0 := rfl
theorem pair (f : ℕ → ℕ) (b d : ℕ) :
    board f (b+2) d = board f b d +
      tot (fun y => f (b+y+1) + f (b+y+2)) d := by
  unfold board
  simp only [tot]
  rw [tot_add, ← Nat.add_assoc]
  simp_rw [show ∀ y, b+1+y+1=b+y+2 from fun y => by omega]

theorem strip (f : ℕ → ℕ) (d : ℕ) :
    board f 1 (d+2) = board f 1 d + (f (d+1) + f (d+2)) := by
  unfold board
  simp only [tot, Nat.zero_add, Nat.add_assoc]

theorem line (f : ℕ → ℕ) (d : ℕ) :
    (Fits f 1 d → d / 2 ≤ board f 1 d) ∧
    (Flat f 1 d → board f 1 d = d / 2) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [board,tot]
  | one =>
    constructor
    · intro _
      exact Nat.zero_le _
    · intro h
      simp [board,tot,h.1]
  | more d ih _ =>
    rw [strip]
    constructor
    · intro h
      have h0 := ih.1 (fun i hi => h i (by omega))
      have h1 := h d (by omega)
      omega
    · intro h
      have h0 := ih.2 ⟨h.1,fun i hi => h.2 i (by omega)⟩
      have h1 := h.2 d (by omega)
      omega

theorem filled (f : ℕ → ℕ) (b d : ℕ) :
    (Fits f b d → b*d / 2 ≤ board f b d) ∧
    (Flat f b d → board f b d = b*d / 2) := by
  induction b using Nat.twoStepInduction with
  | zero => simp [empty]
  | one => simpa using line f d
  | more b ih _ =>
    rw [pair, Nat.add_mul]
    have h1 (k : ℕ) : tot (fun _ => 1) k = k := by
      induction k <;> simp_all [tot]
    constructor
    · intro h
      have h0 := ih.1 (fun i hi => h i (by omega))
      have h2 := tot_le (fun _ => 1) (fun y => f (b+y+1) + f (b+y+2)) d
        (fun y hy => h (b+y) (by omega))
      rw [h1] at h2
      omega
    · intro h
      have h0 := ih.2 ⟨h.1,fun i hi => h.2 i (by omega)⟩
      have hu (y : ℕ) (hy : y < d) := h.2 (b+y) (by omega)
      have h2 := tot_le (fun _ => 1) (fun y => f (b+y+1) + f (b+y+2)) d
        (fun y hy => (hu y hy).ge)
      have h3 := tot_le (fun y => f (b+y+1) + f (b+y+2)) (fun _ => 1) d
        (fun y hy => (hu y hy).le)
      rw [h1] at h2 h3
      omega

end DominoLength
