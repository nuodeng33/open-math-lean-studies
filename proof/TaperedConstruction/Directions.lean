module

public import TaperedConstruction.Rows

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

lemma Starts.add_high {p : ℝ[X]} {k n : ℕ} (h : Starts p k) (q : ℝ[X]) (hk : k < n) :
    Starts (p+X^n*q) k := by
  constructor
  · intro i hi
    rw [coeff_add,h.1 i hi,coeff_X_pow_mul',ite_eq_right (by omega),zero_add]
  · rw [coeff_add,coeff_X_pow_mul',ite_eq_right hk.not_ge,add_zero]
    exact h.2

/-- One output direction, assigned to actual and free sides. -/
structure Test (p : Widths) (s a : ℕ) (f g : ℕ → ℝ[X]) : Prop where
  prior : ∀ i < a, f i = 0 ∧ g i = 0
  actual : ∀ i < p.w 0, f i ∈ (p.dataAt (p.stop s i)).Z i
  free : ∀ i < p.w 0, g i ∈ (p.dataAt (p.stop s i)).V

namespace Row
variable {p : Widths} {s k a : ℕ} {u : Row} {f g : ℕ → ℝ[X]}

theorem Valid.pair_direction (h : u.Valid p s) {j : ℕ} (hj : j < u.count)
    {k : ℕ} (hk : k < u.stride p) :
    ∃ F ∈ (p.dataAt u.depth).Z (u.first+j),
      ∃ G ∈ (p.dataAt u.depth).V, Starts (F + X^(p.L u.depth)*G) k := by
  have hw : u.first+j < p.w 0 := by have := h.within; omega
  have ha := p.at_stop hw s
  rw [h.last j hj] at ha
  rcases lt_or_ge k (p.L u.depth) with lt|le
  · obtain ⟨F,hf,hstart⟩ := (p.side_rich _ ha).starts lt
    exact ⟨F,hf,0,Submodule.zero_mem _,by simpa⟩
  unfold stride at hk
  obtain ⟨G,hg,hstart⟩ := (p.source_rich u.depth).starts
    (show k-p.L u.depth < p.N u.depth by omega)
  refine ⟨0,Submodule.zero_mem _,G,hg,?_⟩
  simpa only [zero_add,Nat.add_sub_of_le le] using hstart.shift (p.L u.depth)

theorem Valid.direction (h : u.Valid p s) (hk : k < u.length p) :
    ∃ f g, Test p s u.first f g ∧ Starts (u.segment p f g) k := by
  let w := u.stride p
  have hw : 0 < w := by unfold length at hk; exact Nat.pos_of_mul_pos_left (Nat.zero_le k |>.trans_lt hk)
  let j := k/w
  have hj : j < u.count := (Nat.div_lt_iff_lt_mul hw).mpr hk
  obtain ⟨F,hf,G,hg,hstart⟩ := h.pair_direction hj (Nat.mod_lt k hw)
  let f := fun i : ℕ => if i = u.first+j then F else 0
  let g := fun i : ℕ => if i = u.first+j then G else 0
  refine ⟨f,g,⟨fun i hi => ?_,fun i _ => ?_,fun i _ => ?_⟩,?_⟩
  · simp [f,g,(hi.trans_le (Nat.le_add_right u.first j)).ne]
  · unfold f
    split
    next he => rw [he,h.last j hj]; exact hf
    · exact Submodule.zero_mem _
  · unfold g
    split
    next he => rw [he,h.last j hj]; exact hg
    · exact Submodule.zero_mem _
  rw [segment,block,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp only [f,g,↓reduceIte]
    have he : j*u.stride p+k%w=k := Nat.div_add_mod' k w
    exact he ▸ hstart.shift (j*u.stride p)
  · intro i _ hi
    simp [f,g,hi]

theorem prior_zero (h : Test p s (u.first+u.count) f g) : u.segment p f g = 0 := by
  rw [segment,block]
  apply Finset.sum_eq_zero
  intro j hj
  have he := h.prior (u.first+j) (Nat.add_lt_add_left (Finset.mem_range.mp hj) _)
  rw [he.1,he.2,mul_zero,add_zero,mul_zero]

end Row
end
end MultiplicationBudget.TaperedConstruction
