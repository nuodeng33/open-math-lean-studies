module

public import RankCompetition.TR05.JetTerminalPiece

/-!
A coordinate display reads the single surviving term of each diagonal and
the coefficient selected by each terminal convolution.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical

namespace RankCompetition.TR05.Jet.Terminal

open Circuit

variable {A B : Type} {N u k L : ℕ} {z : Seed A B} {X : Fin k → A} {Y : Fin L → B}
  {G : ℕ → Fin k → ℝ} {b : Fin L → ℕ} {d : Fin (u-1) → ℕ}

namespace Display

variable (hz : Display z N X Y G b) (i : Fin k) (j : Fin L)

include hz in
theorem raw {a c : ℕ} (ha : a < N) (hc : c < N) (hb : b j < N) :
    rawCell z a c (X i,Y j) = if N-1-b j = c then G a i else 0 := by
  change dx z a (X i) * dy z c (Y j) = _
  rw [hz.1 a ha, hz.2 c hc]
  split_ifs <;> first | omega | exact mul_one _ | exact mul_zero _

include hz in
theorem diagonal {a c : ℕ} (ha : a < N) (hc : c < N) (hb : b j < N) :
    lastCell z a c (X i,Y j) =
      if N-1-b j ≤ c ∧ c-(N-1-b j) ≤ a then G (a-(c-(N-1-b j))) i else 0 := by
  induction a generalizing c with
  | zero =>
    rw [lastCell, hz.raw i j ha hc hb, Nat.zero_sub]
    split_ifs <;> first | rfl | omega
  | succ a ih =>
    cases c with
    | zero =>
      rw [lastCell, hz.raw i j ha hc hb, Nat.zero_sub, Nat.sub_zero]
      split_ifs <;> first | rfl | omega
    | succ c =>
      rw [lastCell, Pi.add_apply, hz.raw i j ha hc hb, ih (by omega) (by omega)]
      by_cases h : N-1-b j = c+1
      · rw [ite_eq_left h, ite_eq_right (by omega), add_zero, ite_eq_left (by omega),
          show c+1-(N-1-b j) = 0 by omega, Nat.sub_zero]
      · rw [ite_eq_right h, zero_add]
        split_ifs
        · rw [show a+1-(c+1-(N-1-b j)) = a-(c-(N-1-b j)) by omega]
        · omega
        · omega
        · rfl

include hz in
theorem radial {s : ℕ} (hs : s < N) (hb : b j < N) :
    line z (N-1-s) (X i,Y j) = if s ≤ b j then G (b j-s) i else 0 := by
  rw [convolution, Finset.sum_apply]
  have h (a : ℕ) (ha : a ∈ range (N-1-s+1)) :
      outer (dx z a) (dy z (N-1-s-a)) (X i,Y j) =
        if a+s = b j then G a i else 0 := by
    have := mem_range.mp ha
    change rawCell z a (N-1-s-a) (X i,Y j) = _
    rw [hz.raw i j (by omega) (by omega) hb]
    split_ifs <;> first | rfl | omega
  rw [sum_congr rfl h]
  by_cases hsb : s ≤ b j
  · rw [sum_eq_single (b j-s)]
    · rw [ite_eq_left (by omega), ite_eq_left hsb]
    · intro a _ ha
      exact ite_eq_right (by omega)
    · intro ha
      rw [mem_range] at ha
      omega
  · rw [ite_eq_right hsb]
    exact sum_eq_zero (fun a _ => ite_eq_right (by omega))

include hz in
theorem firstTerm {m s : ℕ} (hm : m < N) (hs : s < N) (hb : b j < N) :
    lastCell z (N-1-m) (N-1-s) (X i,Y j) =
      if s ≤ b j ∧ m+(b j-s) < N then G (N-1-(m+(b j-s))) i else 0 := by
  rw [hz.diagonal i j (by omega) (by omega) hb]
  split_ifs
  · rw [show N-1-m-(N-1-s-(N-1-b j)) = N-1-(m+(b j-s)) by omega]
  · omega
  · omega
  · rfl

include hz in
theorem secondTerm {m s : ℕ} (hs : s < N) (hb : b j < N) :
    (if m+s<N then lastCell z (N-1) (N-1-(m+s)) else 0) (X i,Y j) =
      if s ≤ b j ∧ m ≤ b j-s then G (N-1-(b j-s-m)) i else 0 := by
  by_cases h : m+s < N
  · rw [ite_eq_left h, hz.diagonal i j (by omega) (by omega) hb]
    split_ifs
    · rw [show N-1-(N-1-(m+s)-(N-1-b j)) = N-1-(b j-s-m) by omega]
    · omega
    · omega
    · rfl
  · rw [ite_eq_right h, Pi.zero_apply, ite_eq_right (by omega)]

end Display

theorem measure (hn : 0 < N) (hd : ∀ i, 1 ≤ d i ∧ d i+1 < N)
    (hb : ∀ j, b j < N) (hz : Display z N X Y G b)
    (v : Index N u) (p : Fin k × Fin L) :
    piece (u:=u) z N d v (X p.1,Y p.2) = observed (N:=N) (u:=u) d G b v p := by
  have hj := hb p.2
  rcases v with _ | ⟨_ | a, s⟩
  · rw [piece, observed, hz.diagonal p.1 p.2 (by omega) hn hj, Nat.zero_sub, Nat.sub_zero]
    split_ifs <;> first | rfl | omega
  · exact hz.radial p.1 p.2 s.isLt hj
  · have ha := hd a
    simp only [piece, observed, residual, Pi.sub_apply,
      hz.firstTerm p.1 p.2 (show d a < N by omega) s.isLt hj,
      hz.secondTerm p.1 p.2 (m:=d a) s.isLt hj]
    by_cases h : s.val ≤ b p.2
    · simp only [h, true_and, ite_true]
    · simp only [h, false_and, ite_false, sub_zero]

end RankCompetition.TR05.Jet.Terminal
