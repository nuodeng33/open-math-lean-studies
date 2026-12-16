import ParityPlane

noncomputable section
namespace MAIS.CoinLine.Parity.Plane
open Length827Trap

def compatible (m : Length827Bridge.Mask) (w : W) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 68 →
    (Length827Bridge.onTie m i = true → 0 ≤ lin (cut i) w) ∧
    (Length827Bridge.onTie m i = false → lin (cut i) w ≤ 0)

theorem side {b : Bool} {w : W} (h : w ∈ polygon b) :
    0 < lin (cut (first b)) w ∧ lin (cut (last b+1)) w < 0 ∧
    0 < w.1 ∧ 5*w.1+12*w.2 < 0 ∧
    (if b then 70000 < 1000000*w.1 else 1000000*w.1 < 70000) := by
  have ok : verify (region b) (limits b) (if b then bounds1 else bounds0) = true := by
    cases b <;> decide +kernel
  have s := certified h ok
  simp only [strong, limits, List.mem_cons, List.not_mem_nil, or_false] at s
  have a := s _ (.inl rfl)
  have d := s _ (.inr (.inl rfl))
  have e := s _ (.inr (.inr (.inl rfl)))
  have f := s _ (.inr (.inr (.inr (.inl rfl))))
  have g := s _ (.inr (.inr (.inr (.inr rfl))))
  rw [relation] at d
  refine ⟨a,by linarith only [d],?_⟩
  norm_num [X,lin] at e f
  refine ⟨by linarith,by linarith,?_⟩
  cases b <;> norm_num [lin] at g ⊢ <;> linarith

theorem separate : Disjoint (polygon false) (polygon true) := by
  rw [Set.disjoint_left]
  intro w h1 h2
  exact lt_asymm (show 1000000*w.1 < 70000 from (side h1).2.2.2.2)
    (show 70000 < 1000000*w.1 from (side h2).2.2.2.2)

theorem cut_order {b : Bool} {w : W} (h : w ∈ polygon b) {i k : Nat}
    (lt : i < k) : lin (cut k) w < lin (cut i) w := by
  have eq : lin (cut k) w - lin (cut i) w =
      3060000000*((k:ℝ)-i)*(5*w.1+12*w.2) := by
    simp only [cut,lin];push_cast;ring
  apply sub_neg.mp
  rw [eq]
  exact mul_neg_of_pos_of_neg
    (mul_pos (by norm_num) (sub_pos.mpr (Nat.cast_lt.mpr lt))) (side h).2.2.2.1

theorem prefix_cell {b : Bool} {w : W} {m : Length827Bridge.Mask}
    (h : w ∈ polygon b) (hm : compatible m w) :
    ∃ j, (first b ≤ j ∧ j ≤ last b) ∧ weak (Length827Trap.cell (region b) j) w ∧
      Length827Bridge.forward m = offset j := by
  let A := Finset.filter (fun i => Length827Bridge.onTie m i = true) (Finset.Icc 1 68)
  obtain ⟨p,n,_⟩ := side h
  have hc : 1 ≤ first b ∧ first b ≤ 68 ∧ 1 ≤ last b+1 ∧ last b+1 ≤ 68 := by
    cases b <;> decide
  have hp : first b ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.1,hc.2.1⟩,?_⟩
    cases e : Length827Bridge.onTie m (first b) with
    | true => rfl
    | false => exact False.elim (p.not_ge ((hm _ hc.1 hc.2.1).2 e))
  have he : A.Nonempty := ⟨_,hp⟩
  let j := A.max' he
  have hj : j ∈ A := A.max'_mem he
  obtain ⟨hcj,hmj⟩ := Finset.mem_filter.mp hj
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hcj
  have hp' := (hm j hl hu).1 hmj
  have hh (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 68) : Length827Bridge.onTie m i = true ↔ i ≤ j := by
    constructor
    · exact fun hx => Finset.le_max' A i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hi'⟩,hx⟩)
    intro hx
    rcases lt_or_eq_of_le hx with hi''|rfl
    · cases hx' : Length827Bridge.onTie m i with
      | true => rfl
      | false => exact False.elim ((hp'.trans_lt (cut_order h hi'')).not_ge ((hm _ hi hi').2 hx'))
    · exact hmj
  have hhi : j ≤ last b := by
    by_contra! hle
    have hx := (hh _ hc.2.2.1 hc.2.2.2).mpr hle
    exact n.not_ge ((hm _ hc.2.2.1 hc.2.2.2).1 hx)
  refine ⟨j,⟨Finset.le_max' _ _ hp,hhi⟩,?_,Length827Bridge.shift_eq hu hh⟩
  intro a ha
  rcases List.mem_append.mp ha with hm' | hm'
  · exact h _ hm'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm'
  rcases hm' with rfl|rfl
  · exact hp'
  · rw [relation]
    have h0 : j+1 ≤ 68 := (Nat.succ_le_succ hhi).trans hc.2.2.2
    have h1 : 1 ≤ j+1 := Nat.succ_pos _
    exact neg_nonneg.mpr ((hm _ h1 h0).2
      (Bool.eq_false_iff.mpr (mt (hh _ h1 h0).mp (by omega))))

end MAIS.CoinLine.Parity.Plane
