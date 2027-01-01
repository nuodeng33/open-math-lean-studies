import FermatWordHit

namespace FermatWord
noncomputable section

variable {d : ℕ} [NeZero d] {I : Type} [Fintype I]

def Removable (a : I → ZMod d) : Prop :=
  ∃ S : Finset I, S.Nonempty ∧ ∀ (A : Type) [AddCommGroup A] (f : ZMod d → A),
    Distributed f → (∀ x, f (-x) = -f x) → (∑ i ∈ S, f (a i)) = 0

theorem place_fract (a : ZMod d) : Int.fract (place a) = place a := by
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  apply Int.fract_eq_self.mpr
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
    (div_lt_one hp).mpr (Nat.cast_lt.mpr (ZMod.val_lt a))⟩

theorem place_nz (a : ZMod d) (ha : a ≠ 0) : Int.fract (place a) ≠ 0 := by
  rw [place_fract]
  have hp : a.val ≠ 0 := by
    intro h
    exact ha (by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero])
  exact div_ne_zero (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr (NeZero.ne d))

def ConstantAge (c : ℝ) (x : I → ℝ) : Prop :=
  (∀ i, Int.fract (x i) ≠ 0) → (∑ i, Int.fract (x i)) = c

theorem line_removes (a : I → ZMod d) (ha : ∀ i, a i ≠ 0)
    (v : I → ℤ) (hv : ∃ i, v i ≠ 0) (c : ℝ)
    (hc : ∀ t : ℝ, ConstantAge c (fun i => place (a i) + v i * t)) :
    Removable a := by
  let S := Finset.univ.filter (fun i => v i ≠ 0)
  let T := Finset.univ.filter (fun i => ¬ v i ≠ 0)
  obtain ⟨k,hk⟩ := hv
  refine ⟨S,⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩⟩, ?_⟩
  intro A _ f hf ho
  have sub (i : I) : i ∈ S ↔ v i ≠ 0 := by simp [S]
  rw [Finset.sum_subtype S sub (fun i => f (a i))]
  apply sum_line (fun i : {i // v i ≠ 0} => a i) (fun i => ha i)
      (fun i => v i) (fun i => i.property)
      (c - ∑ i ∈ T, Int.fract (place (a i))) _ f hf ho
  intro t ht
  have ht' (i : I) : Int.fract (place (a i) + v i * t) ≠ 0 := by
    by_cases h : v i = 0
    · simpa [h] using place_nz (a i) (ha i)
    · exact ht ⟨i,h⟩
  have eqn := hc t ht'
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => v i ≠ 0)] at eqn
  rw [eq_sub_iff_add_eq]
  refine Eq.trans ?_ eqn
  congr 1
  · exact (Finset.sum_subtype S sub (fun i => Int.fract (place (a i) + v i * t))).symm
  · apply Finset.sum_congr rfl
    intro i hi
    have hz : v i = 0 := not_ne_iff.mp (Finset.mem_filter.mp hi).2
    simp [hz]

end
end FermatWord
