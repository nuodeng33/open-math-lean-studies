import DominoPair

namespace DominoLength

open ThickWindow

def red (i : ℕ) := 2*i + 2

theorem mark (r j : ℕ) :
    weights red r j = if 1 < j ∧ j ≤ 2*r ∧ j % 2 = 0 then 1 else 0 := by
  induction r with
  | zero =>
    simp [weights,tot]
    omega
  | succ r ih =>
    unfold weights at *
    rw [tot,ih]
    unfold red
    split_ifs <;> omega

theorem colouring (b d : ℕ) : Flat (weights red ((b+d-1)/2)) b d := by
  constructor
  · rw [mark]
    simp
  intro u hu
  rw [mark, mark]
  split_ifs <;> omega

theorem optimal {e : ℕ → ℕ} {r m : ℕ} (hh : Hits e r m 3)
    (b : ℕ) (hb : b ≤ m) :
    tot (fun i => amount m b (red i)) ((m-1)/2) = b*(m-b)/2 ∧
    b*(m-b)/2 ≤ tot (fun i => amount m b (e i)) r := by
  have h : b+(m-b)=m := by omega
  have ha := (filled _ _ _).2 (colouring b (m-b))
  have hf : Fits (weights e r) b (m-b) :=
    fun i hi => neighbours hh i (by omega)
  have hc := (filled _ _ _).1 hf
  rw [balance,h] at ha hc
  exact ⟨ha,hc⟩

theorem obstruction {R : Type*} [CommRing R] [IsDomain R] {s : R}
    {e : ℕ → ℕ} {r m : ℕ} (C : Comparison s e r m 3) (hs : s ≠ 0)
    (ob : ∀ u h g, ¬ Function.Surjective (C.data u h g).r)
    (b : ℕ) (hb : b ≤ m) (size : ℕ)
    (bound : tot (fun j => min b (e j) - (b - (m-e j))) r ≤ size) :
    tot (fun i => amount m b (red i)) ((m-1)/2) = b*(m-b)/2 ∧
    b*(m-b)/2 ≤ size := by
  have hp := optimal (occupy C hs ob) b hb
  exact ⟨hp.1, hp.2.trans ((tot_le _ _ _ (fun j _ => piece m b (e j) hb)).trans bound)⟩

end DominoLength
