module

public import LogRank.SignalInformation

/-! The steering variable and the tests can be chosen anew for
each input law. The next implication only needs the guarantees
under the uniform law of the maximizing subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive Correlation SparsePhase

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {e : ℝ} {K p L R : ℕ}

def Admits (f : X → Y → Bool) (L : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (M : Scheme X Y I L),
    M.information ≤ L ∧ ∀ b, Accurate f b (M.action b)

theorem Admits.up {t : ℕ} (h : Admits f L) (hl : L ≤ t) : Admits f t := by
  obtain ⟨I,_,M,hi,ha⟩ := h
  let M' : Scheme X Y I t :=
    { prob := M.prob, left := M.left, right := M.right, accept := M.accept
      pos := M.pos, total := M.total, prior := M.prior, rows := M.rows, cols := M.cols
      bounded := M.bounded
      cost := fun i b => (M.cost i b).mono (pow_le_pow_right₀ (by norm_num) hl) }
  exact ⟨I,inferInstance,M',hi.trans (Nat.cast_le.mpr hl),ha⟩

def expense (L : ℕ) := Correlation.exponent (512*(L+2)) 1

theorem Admits.excludes [Nonempty X] [Nonempty Y] (h : Admits f L)
    (hc : Calibrated f b (512*(L+2)) 1 e) : False := by
  let t := 128*(L+2)
  obtain ⟨I,_,M,hi,ha⟩ := h
  let M' : Scheme X Y I t :=
    { prob := M.prob, left := M.left, right := M.right, accept := M.accept
      pos := M.pos, total := M.total, prior := M.prior, rows := M.rows, cols := M.cols
      bounded := M.bounded
      cost := fun i b => (M.cost i b).mono
        (pow_le_pow_right₀ (by norm_num) (by unfold t; omega)) }
  have ht : threshold t ≤ Correlation.exponent (512*(L+2)) 1 := by
    unfold threshold t Correlation.exponent
    omega
  have hu := M'.required hc ht (ha b)
  change ((128*(L+2):ℕ):ℝ) ≤ 64*(M.information+2) at hu
  push_cast at hu
  linarith only [hi,hu,Nat.cast_nonneg (α := ℝ) L]

theorem extract [Nonempty X] [Nonempty Y] (hr : 0 < R)
    (h : ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
      Admits (block f S T) L) : SignTest.Patch f R ((2+height R)*expense L) := by
  have hε : 0 < floorRate R := by unfold floorRate; positivity
  obtain ⟨b,hm⟩ := minority f
  obtain ⟨A,T,hb⟩ := Correlation.select f b hε (expense L)
  obtain ⟨ha,hz⟩ := hb.large (by unfold expense Correlation.exponent; positivity) hr hm
  have hp := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le ha)
  have hA := card_pos.mp (Nat.pos_of_mul_pos_right hp)
  have hT := card_pos.mp (Nat.pos_of_mul_pos_left hp)
  let _ := hA.to_subtype
  let _ := hT.to_subtype
  refine ⟨A,T,b,?_,?_⟩
  · rw [pow_mul]
    apply ha.trans
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (lt_two_height R).le
  have he : rate f b A T ≤ 2*floorRate R := by
    by_contra! hh
    exact (h A T hA hT).excludes (hb.calibrated hε hh.le hz)
  have hx := to_sparse hr hA hT he
  rw [SparseAt,count_inside,Fintype.card_coe,Fintype.card_coe] at hx
  exact (Nat.mul_le_mul_right _ (by omega : R ≤ 2*R)).trans hx

end LogRank.Signal
