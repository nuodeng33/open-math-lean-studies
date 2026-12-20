module

public import BasinShape

@[expose] public section

/-! The transfer from simultaneous logistic updates to the pinned algebraic
lemmas. Neither future purity nor a bound on residuals is imposed. -/
noncomputable section
open MAIS.O8PureMask
namespace MAIS.CoinLine.Mixed
variable {L m : ℕ} {ε η : ℝ} {S : Net m} {j : Fin m} {P : Shape L}

structure Valid (L : ℕ) (ε η : ℝ) : Prop where
  length : 0 < L
  eps : 0 < ε
  upper : ε ≤ 1
  pos : 0 < η
  small : η * B L < 1

theorem Tracks.factor (h : Tracks P (S j)) (t : Datum L → ℝ) (ε : ℝ) :
    (∑ i ∈ live L (S j).2, residual ε S i * label i * t i) =
      P.y * ∑ i ∈ live L (S j).2, residual ε S i * t i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(h.active hi).1]
  ring

theorem Tracks.readout (h : Tracks P (S j)) (ε η : ℝ) :
    -P.y * (update L ε η S j).1 =
      nextReadout η (-P.y * (S j).1) (residual (L := L) ε S) (g (S j).2) := by
  change -P.y * ((S j).1 + η * ∑ i ∈ live L (S j).2, residual ε S i * label i * g (S j).2 i)
    = -P.y * (S j).1 - η * ∑ i ∈ live L (S j).2, residual ε S i * g (S j).2 i
  rw [h.factor (g (S j).2) ε]
  let R := ∑ i ∈ live L (S j).2, residual ε S i * g (S j).2 i
  change -P.y * ((S j).1 + η * (P.y * R)) = -P.y * (S j).1 - η * R
  rw [show -P.y * ((S j).1 + η * (P.y * R)) =
    -P.y * (S j).1 - η * P.y^2 * R by ring, P.sign, mul_one]

theorem Tracks.preactivation (h : Tracks P (S j)) (ε η : ℝ) (w : Point) :
    gate (update L ε η S j).2 w =
      nextGate η (-P.y * (S j).1) (gate (S j).2 w) (residual ε S)
        (g (S j).2) (fun i : Datum L => ip (x i) w) := by
  rw [full_gate, h.factor (fun i => ip (x i) w) ε]
  unfold nextGate live
  ring

theorem Tracks.gate_noninc (h : Tracks P (S j)) (hv : Valid L ε η)
    {w : Point} (hw : ∀ i : Datum L, 0 ≤ ip (x i) w) :
    gate (update L ε η S j).2 w ≤ gate (S j).2 w := by
  rw [h.preactivation]
  exact nextGate_le hv.pos.le h.1.le (fun i => (res_pos hv.eps hv.upper S i).le) hw

theorem Tracks.probe_noninc (h : Tracks P (S j)) (hv : Valid L ε η) :
    gate (update L ε η S j).2 (probe L) ≤ gate (S j).2 (probe L) := by
  apply h.gate_noninc hv
  intro i
  simp only [ip, x, probe]
  positivity

theorem Tracks.propagates (h : Tracks P (S j)) (hv : Valid L ε η) :
    Tracks P (update L ε η S j) := by
  have hβ (i : Datum L) := (res_pos hv.eps hv.upper S i).le
  constructor
  · rw [h.readout]
    exact (mul_pos (sub_pos.mpr hv.small) h.1).trans_le
      (nextReadout_lower hv.pos.le h.1.le (by unfold B; positivity) P.gap.le
        hβ (res_mass hv.length hv.eps hv.upper _ _) P.nn P.bound h.2)
  · intro i
    unfold g
    rw [h.preactivation, h.readout]
    exact nextGate_invariant hv.pos.le h.1.le P.gap.le (P.nn i)
      hβ P.nn (fun k => (P.gram i k).trans_eq (by simp only [ip, x]; ring)) h.2 (h.2 i)

def Safe (L : ℕ) (S : Net m) : Prop :=
  ∀ j, off L (S j).2 ∨ ∃ P : Shape L, Tracks P (S j)

theorem Basin.safe (h : Basin L S) : Safe L S := by
  intro j
  rcases h j with h | ⟨s,d,h⟩
  · exact Or.inl h
  · obtain ⟨P, _, hP⟩ := h.to_tracks
    exact Or.inr ⟨P,hP⟩

theorem Safe.next (h : Safe L S) (hv : Valid L ε η) : Safe L (update L ε η S) := by
  intro j
  rcases h j with h | ⟨P,h⟩
  · rw [off_fixed h]
    exact Or.inl h
  · exact Or.inr ⟨P,h.propagates hv⟩

theorem Safe.signed (h : Safe L S) (i : Datum L) : label i * f S (x i) ≤ 0 := by
  unfold f
  rw [Finset.mul_sum]
  apply Finset.sum_nonpos
  intro j _
  by_cases hi : 0 < g (S j).2 i
  · rcases h j with ho | ⟨P,hP⟩
    · exact (ho i).not_gt hi |>.elim
    · unfold term
      rw [← mul_assoc, (hP.active (mem_live.mpr hi)).1]
      apply mul_nonpos_of_nonpos_of_nonneg _ (le_max_right _ _)
      linarith only [hP.1]
  · change label i * ((S j).1 * max (g (S j).2 i) 0) ≤ 0
    simp [max_eq_right (not_lt.mp hi)]

theorem Safe.lower (h : Safe L S) (hv : Valid L ε η) (i : Datum L) :
    weight ε i / 2 ≤ residual ε S i := by
  apply div_le_div_of_nonneg_left (weight_pos hv.eps hv.upper i).le
    (add_pos zero_lt_one (Real.exp_pos _))
  linarith only [Real.exp_le_one_iff.mpr (h.signed i)]

theorem Tracks.drop (h : Tracks P (S j)) (hv : Valid L ε η) (hs : Safe L S)
    (i : Datum L) (hi : 0 < g (S j).2 i) :
    g (update L ε η S j).2 i ≤ g (S j).2 i - η * P.δ * (weight ε i / 2 * ip (x i) (x i)) := by
  have hm := mem_live.mpr hi
  have hsum : residual ε S i * ip (x i) (x i) ≤
      ∑ k ∈ live L (S j).2, residual ε S k * ip (x k) (x i) :=
    Finset.single_le_sum (f := fun k => residual ε S k * ip (x k) (x i))
      (fun k _ => mul_nonneg (res_pos hv.eps hv.upper S k).le (x_ip_pos _ _).le) hm
  unfold g
  rw [h.preactivation]
  apply sub_le_sub le_rfl
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.active hm).2.le hv.pos.le)
    ((mul_le_mul_of_nonneg_right (hs.lower hv i) (x_ip_pos i i).le).trans hsum)
    (mul_nonneg (half_pos (weight_pos hv.eps hv.upper i)).le (x_ip_pos _ _).le)
    (mul_nonneg hv.pos.le h.1.le)

#print axioms Tracks.propagates
#print axioms Tracks.drop
end MAIS.CoinLine.Mixed
