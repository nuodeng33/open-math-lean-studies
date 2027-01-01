import VolumeWreathFloor

/-! Add one specified nonminimal coordinate after using the complete
bottom row. The construction is on multiplicities, without labels
distinguishing reorderings of one tensor. -/
noncomputable section
namespace VolumeWreath.Palette
open scoped Classical

variable {p : Palette} {k : ℕ}

def atom (x y : p.A) : ℕ := if x = y then 1 else 0

theorem atom_total (x : p.A) : ∑ y, atom x y = 1 := by simp [atom]

theorem self (x : p.A) : atom x x = 1 := by simp [atom]

theorem other {x y : p.A} (h : x ≠ y) : atom x y = 0 := by simp [atom,h]

def lift (x : p.A) (hx : p.a < p.grade x) : p.Word (p.r+1) := by
  refine ⟨fun y => p.low y + atom x y, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, atom_total]; rfl
  intro y _
  change p.low y + atom x y ≤ 1
  by_cases h : x = y
  · subst y
    simp [low, self, hx.ne']
  · rw [other h, Nat.add_zero]
    unfold low
    split <;> omega

theorem lift_count (x : p.A) (hx : p.a < p.grade x) (y : p.A) :
    count (lift x hx) y = p.low y + atom x y := rfl

theorem lift_self (x : p.A) (hx : p.a < p.grade x) :
    count (lift x hx) x = 1 := by simp [lift_count, low, self, hx.ne']

theorem lift_weight (x : p.A) (hx : p.a < p.grade x) :
    weight (lift x hx) = p.r * p.a + p.grade x := by
  unfold weight
  simp only [lift_count, Nat.add_mul, Finset.sum_add_distrib]
  have h : ∑ y, p.low y * p.grade y = p.r * p.a := volume_weight (p := p)
  rw [h]
  simp [atom]

theorem entry_cost {x : p.A} {w : p.Word k} (hx : 0 < count w x) :
    k * p.a + (p.grade x - p.a) ≤ weight w := by
  rw [split]
  apply Nat.add_le_add_left
  have h₀ : p.grade x - p.a ≤ excess w x := Nat.le_mul_of_pos_left _ hx
  exact le_trans h₀
    (Finset.single_le_sum (f := excess w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

theorem lift_only {x : p.A} {w : p.Word (p.r+1)}
    (hn : p.a < p.grade x) (hx : 0 < count w x)
    (hw : weight w ≤ p.r * p.a + p.grade x) : w = lift x hn := by
  have hsub : ∀ y, atom x y * (p.grade y - p.a) ≤ excess w y := by
    intro y
    by_cases h : x = y
    · subst y
      rw [self, one_mul]
      exact Nat.le_mul_of_pos_left _ hx
    · rw [other h, zero_mul]
      exact Nat.zero_le _
  have he : ∑ y, atom x y * (p.grade y - p.a) = ∑ y, excess w y := by
    apply le_antisymm (Finset.sum_le_sum fun i _ => hsub i)
    rw [split, Nat.add_mul, one_mul] at hw
    have hs : ∑ y, atom x y * (p.grade y - p.a) = p.grade x - p.a := by
      simp [atom]
    rw [hs]
    omega
  apply ext_count
  apply fill _ ((size w).trans (size _).symm)
  intro y
  rw [lift_count]
  by_cases h : p.grade y = p.a
  · exact le_trans (cap w y h) (Nat.le_add_right _ _)
  · have hy := fill hsub he y
    unfold excess at hy
    have hh := p.floor y
    have hc := Nat.eq_of_mul_eq_mul_right (show 0 < p.grade y - p.a by omega) hy
    omega

end VolumeWreath.Palette
