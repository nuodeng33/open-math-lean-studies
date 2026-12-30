import TideWave

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def whole (x : ℚ) : Prop := ∃ z : ℤ, x = z

theorem whole_nul : whole 0 := ⟨0,by simp⟩

theorem whole_add {x y : ℚ} (hx : whole x) (hy : whole y) : whole (x+y) := by
  rcases hx with ⟨a,rfl⟩
  rcases hy with ⟨b,rfl⟩
  exact ⟨a+b,by simp⟩

theorem whole_sub {x y : ℚ} (hx : whole x) (hy : whole y) : whole (x-y) := by
  rcases hx with ⟨a,rfl⟩
  rcases hy with ⟨b,rfl⟩
  exact ⟨a-b,by simp⟩

theorem whole_mul (p : ℕ) {x : ℚ} (hx : whole x) : whole (p*x) := by
  rcases hx with ⟨a,rfl⟩
  exact ⟨(p:ℤ)*a,by simp⟩

theorem whole_size {x : ℚ} (hx : whole x) (he : x ≠ 0) : 1 ≤ |x| := by
  rcases hx with ⟨a,rfl⟩
  have ha : a ≠ 0 := by exact_mod_cast he
  have hg : 1 ≤ |a| := by have := abs_pos.mpr ha; omega
  exact_mod_cast hg

def gap (x : Vec n) : Vec n := fun i => x (i+1)-x i

omit [NeZero n] in
theorem gap_whole {x : Vec n} (hx : ∀ j, whole (lap x j)) (i : ZMod n) :
    whole (gap x (i+1)-gap x i) := by
  have he : gap x (i+1)-gap x i = lap x (i+1) := by
    simp only [lap,gap,Pi.add_apply,Pi.sub_apply,shift,Pi.smul_apply,smul_eq_mul,
      add_neg_cancel_right]
    ring
  rw [he]
  exact hx _

theorem even_gaps {x : Vec n} (hx : ∀ j, whole (lap x j)) (i j : ZMod n) :
    whole (gap x i-gap x j) := by
  have hi : ∀ k : ℕ, whole (gap x (j+k)-gap x j) := by
    intro k
    induction k with
    | zero => simpa using whole_nul
    | succ k ih =>
      have h := whole_add (gap_whole hx (j+k)) ih
      rw [sub_add_sub_cancel] at h
      rwa [Nat.cast_succ,←add_assoc]
  simpa [ZMod.natCast_zmod_val] using hi (i-j).val

theorem wave_gap {x : Vec n} (hx : ∀ j, whole (lap x j)) (j : ZMod n) :
    whole (wave x (j+1)-wave x j) := by
  have ht := even_gaps hx (j+2) (j+ -2)
  simp only [gap] at ht
  rw [show wave x (j+1)-wave x j = x (j+2+1)-x (j+2) -(x (j+ -2+1)-x (j+ -2)) by
    simp only [wave,Pi.sub_apply,shift]
    rw [add_right_comm j 1 2,add_right_comm j 1 (-2)]
    ring]
  exact ht

end
end ShortLevel
