import ParitySafe

/-! The strict > 0 convention resolves a cut uniquely. Both closed
    continuations were checked previously, so no genericity is required. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Finset Length827Trap
attribute [local irreducible] pattern live

def selects (m : Choice) (w : W) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 68 →
    (Length827Bridge.onTie m i = true ↔ 0 < lin (cut i) w)

theorem matching {b : Bool} {w : W} (h : w ∈ polygon b) :
    ∃ j : Fin 69, w ∈ domain (b,j) ∧ selects (headMask j.val) w := by
  let A := (Finset.Icc (1:ℕ) 68).filter fun i => 0 < lin (cut i) w
  have hc : 1 ≤ first b ∧ first b ≤ 68 := by cases b <;> decide
  have hp : (first b) ∈ A := mem_filter.mpr ⟨mem_Icc.mpr hc,(side h).1⟩
  have hn : A.Nonempty := ⟨_,hp⟩
  let j := A.max' hn
  obtain ⟨hj,hj'⟩ := mem_filter.mp (show j ∈ A from A.max'_mem hn)
  have hjs := mem_Icc.mp hj
  have hx : selects (headMask j) w := by
    intro i hi hi'
    rw [head_iff]
    constructor
    · intro hu
      rcases lt_or_eq_of_le hu with hl|he
      · exact hj'.trans (cut_order h hl)
      · exact he.symm ▸ hj'
    · exact fun hs => le_max' A i (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hi'⟩,hs⟩)
  refine ⟨⟨j,by omega⟩,⟨h,?_⟩,hx⟩
  intro i hi hi'
  constructor
  · exact fun h0 => ((hx i hi hi').mp h0).le
  · exact fun h0 => le_of_not_gt fun ht => Bool.false_ne_true (h0.symm.trans ((hx i hi hi').mpr ht))

theorem matching_middle {w : W} (h : Plane.positive w) :
    selects Length827Bridge.full w := fun _ hi _ =>
  ⟨fun _ => positive_active h hi,fun _ => rfl⟩

variable {α σ : ℝ} {r : Phase} {m : Choice}

theorem current_gate (hb : r.1 = α^4) (i : Site) :
    g (u (lift α σ r)) i = α⁻¹ * g (vector r) i := by
  rw [lift,actual_gate,vector,hb]

theorem actual_mask (hα : 0 < α) (hb : r.1 = α^4) (hd : 0 < r.2.1)
    (hs : Safe m σ r) (hm : selects m r.2.2.2) :
    live L (u (lift α σ r)) = pattern m := by
  ext i
  rw [mem_live,current_gate hb,mul_pos_iff_of_pos_left (inv_pos.mpr hα),pattern_iff]
  rcases lt_trichotomy (H i) 0 with h|h|h
  · have hz : g (vector r) i < 0 := lt_of_not_ge fun h0 =>
      (mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h.le) h0).not_gt (hs.2.2.2.2.1 i h.ne)
    simp only [h.not_gt,h.ne,hz.not_gt,false_and,or_self]
  · obtain ⟨hc,hp,hj,_⟩ := tie_index h
    have hc' : c i = 12*(c i/12) := by omega
    have hp' : p i = 255+5*(c i/12) := by omega
    have hh : m (c i) (p i) = Length827Bridge.onTie m (c i/12) :=
      congrArg₂ m hc' hp'
    have he := input.2.2.1
    have hb' : 0 < r.1 := hb.symm ▸ pow_pos hα _
    rw [hh,hm _ (by omega) (by omega),h,vector,axis_step,height_tie h,ray_height,h]
    simp only [Int.cast_zero,mul_zero,zero_add,lt_self_iff_false,true_and,false_or]
    rw [mul_pos_iff_of_pos_left (mul_pos hb' hd),mul_pos_iff_of_pos_left (by positivity)]
  · have hz := (mul_pos_iff_of_pos_left (Int.cast_pos.mpr h : (0:ℝ)<H i)).mp
      (hs.2.2.2.2.1 i h.ne')
    exact iff_of_true hz (.inl h)

theorem output_positive (hα : 0 < α) (hb : r.1 = α^4)
    (hd : 0 < r.2.1) (hs : Safe m σ r) :
    0 < f (lift α σ r) (probe L) ↔ 0 < σ := by
  have hx : 0 < gate (u (lift α σ r)) (probe L) := by
    change 0 < gate (α⁻¹ • axis (α^4) _ _ _) (probe L)
    rw [scaled_gate,←hb]
    exact mul_pos (inv_pos.mpr hα) hs.2.2.2.1
  simp only [f,Fin.sum_univ_one,term]
  change 0 < σ*α*r.2.1 * max (gate (u (lift α σ r)) (probe L)) 0 ↔ _
  rw [max_eq_left hx.le,mul_pos_iff_of_pos_right hx,mul_pos_iff_of_pos_right hd,
    mul_pos_iff_of_pos_right hα]

end MAIS.CoinLine.Parity.Original
