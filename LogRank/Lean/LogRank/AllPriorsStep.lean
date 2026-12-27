module

public import LogRank.ChargeCalibration

/-! A scaled sparse patch and one-step rank reduction for a fixed
table satisfying the test under local relabelings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a : I → ℝ} {c : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

open Correlation SparsePhase SignTest

theorem UniformTest.patch (hf : UniformTest f L) (hr : 0 < R) :
    SignTest.Patch f R ((2+height R)*penalty L) := by
  have hε : 0 < floorRate R := by unfold floorRate; positivity
  obtain ⟨b,hm⟩ := minority f
  obtain ⟨A,T,hb⟩ := Correlation.select f b hε (penalty L)
  obtain ⟨ha,hz⟩ := hb.large (by unfold penalty Correlation.exponent; positivity) hr hm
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
    exact hf _ _ (Subtype.val : ↥A → X) (Subtype.val : ↥T → Y) b _ (hb.calibrated hε hh.le hz)
  have hx := to_sparse hr hA hT he
  rw [SparseAt,count_inside,Fintype.card_coe,Fintype.card_coe] at hx
  exact (Nat.mul_le_mul_right _ (by omega : R ≤ 2*R)).trans hx

def blockBits (R L : ℕ) := (2+height R)*penalty L+4

omit [Nonempty X] [Nonempty Y] in
theorem UniformTest.direction (e : UniformTest f L) {s : ℕ} (hs : 4 ≤ s) (hc : s ≤ R)
    (hf : (bitMatrix f).rank ≤ s) :
    Direction f ((s+1)/2) (2^blockBits R L) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨A,hA⟩ := not_forall.mp hn
  have ha : A.Nonempty := by
    by_contra he
    exact hA (empty_side _ _ _ he)
  intro D
  by_cases hd : D.Nonempty
  · let _ := ha.to_subtype
    let _ := hd.to_subtype
    obtain ⟨U,V,b,hu,hv⟩ :=
      (e.pull (Subtype.val : ↥A → X) (Subtype.val : ↥D → Y)).patch (show 0 < R by omega)
    exact (split_sides (d := (2+height R)*penalty L) hs hf A D ha hd
      ⟨U,V,b,hu,(Nat.mul_le_mul_right _ hc).trans hv⟩).resolve_left hA
  exact empty_side _ _ _ hd

end LogRank.Signal
