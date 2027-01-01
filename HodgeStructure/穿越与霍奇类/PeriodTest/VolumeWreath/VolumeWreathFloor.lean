import VolumeWreathBase

/-! One step suppresses every word on the current floor. Using exactly
r slots at the final step instead leaves just the complete volume word. -/
noncomputable section
namespace VolumeWreath.Palette

variable {p : Palette} {k : ℕ}

theorem cap (w : p.Word k) (x : p.A) (h : p.grade x = p.a) :
    count w x ≤ p.low x := by
  rw [low, ite_eq_left h]
  exact simple w x (by rw [h])

theorem away (w : p.Word k) (x : p.A) (h : p.grade x ≠ p.a)
    (he : excess w x = 0) : count w x = 0 := by
  rcases Nat.mul_eq_zero.mp he with hx | hg
  · exact hx
  · have := p.floor x
    omega

theorem floor_cap (w : p.Word k) (hw : weight w ≤ k * p.a) :
    ∀ x, count w x ≤ p.low x := by
  intro x
  by_cases hx : p.grade x = p.a
  · exact cap w x hx
  have hsum : excess w x ≤ ∑ y, excess w y :=
    Finset.single_le_sum (f := excess w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  rw [split] at hw
  rw [away w x hx (by omega)]
  exact Nat.zero_le _

theorem fill {f g : p.A → ℕ} (h : ∀ i, f i ≤ g i)
    (hs : ∑ i, f i = ∑ i, g i) (x : p.A) : f x = g x := by
  by_contra hx
  exact (Finset.sum_lt_sum (fun i _ => h i)
    ⟨x, Finset.mem_univ _, lt_of_le_of_ne (h x) hx⟩).ne hs

theorem next_min (w : p.Word (p.r+1)) : (p.r+1) * p.a + 1 ≤ weight w := by
  by_contra h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => floor_cap w (by omega) x)
  rw [size] at hsum
  exact Nat.not_succ_le_self p.r hsum

def volume (p : Palette) : p.Word p.r :=
  ⟨p.low, rfl, fun x _ => by unfold low; split <;> omega⟩

theorem volume_weight : weight p.volume = p.r * p.a := by
  rw [split]
  have hzero (x : p.A) : excess p.volume x = 0 := by
    change p.low x * _ = 0
    unfold low
    split
    next he => rw [he, Nat.sub_self, mul_zero]
    next => rw [zero_mul]
  simp [hzero]

theorem volume_only (w : p.Word p.r) (hw : weight w ≤ p.r * p.a) :
    w = p.volume := by
  exact ext_count (fill (floor_cap w hw) (size w))

def step (p : Palette) : Palette where
  A := p.Word (p.r+1)
  fin := wordFinite _ _
  grade := weight
  a := (p.r+1) * p.a + 1
  floor := next_min

end VolumeWreath.Palette
