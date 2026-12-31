import IntegralGrouping

/-! Every integral relation between arbitrary tests of two signs. -/
namespace CubeRelations.Signs

variable {W Γ I Y : Type*} [AddCommGroup W] [Group Γ] [AddCommGroup Y]

abbrev Probe := ℤ → ℤ → ℤ
abbrev Slot := Bool × Bool

def keep (a : W) (t : Bool) : W := if t then a else 0

def weight (p : Probe) : Slot → ℤ
  | (true,true) => p 1 1 - p 1 (-1) - p (-1) 1 + p (-1) (-1)
  | (true,false) => p 1 (-1) - p (-1) (-1)
  | (false,true) => p (-1) 1 - p (-1) (-1)
  | (false,false) => p (-1) (-1)

variable (S : Signs W Γ)

def test (a b : W) (p : Probe) (g : Γ) : ℤ := p (S.χ a g) (S.χ b g)

def Three (v : (Γ → ℤ) → Y) : Prop :=
  ∀ a b c : W, ∃ f : (Γ → ℤ) →+ Y,
    ∀ x y, inside a b c x → inside a b c y → ∀ p : Probe,
      f (S.test x y p) = v (S.test x y p)

theorem splitTest (a b : W) (p : Probe) :
    S.test a b p = ∑ k : Slot,
      weight p k • S.cell (keep a k.1) (keep b k.2) := by
  funext g
  simp only [Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, Pi.smul_apply,
    zsmul_eq_mul (α := ℤ), Int.cast_id, keep, weight, ite_true, Bool.false_eq_true, ite_false,
    test, cell, S.unit]
  rcases S.dichotomy a g with ha | ha <;>
    rcases S.dichotomy b g with hb | hb
  all_goals rw [ha,hb]
  all_goals norm_num
  ring

theorem cellTest (a b : W) :
    S.cell a b = S.test a b (fun x y => if x = 1 ∧ y = 1 then 1 else 0) := rfl

variable {S} {v : (Γ → ℤ) → Y}

theorem toLocal (h : S.Three v) : S.Local (fun a b => v (S.cell a b)) := by
  intro a b c
  obtain ⟨f,hf⟩ := h a b c
  refine ⟨f,?_⟩
  intro x y hx hy
  rw [cellTest]
  exact hf x y hx hy _

theorem onTest (h : S.Three v) (a b : W) (p : Probe) :
    v (S.test a b p) = ∑ k : Slot,
      weight p k • v (S.cell (keep a k.1) (keep b k.2)) := by
  obtain ⟨f,hf⟩ := h a b 0
  rw [← hf a b (by simp [inside]) (by simp [inside]) p, S.splitTest, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, S.cellTest]
  have ha : inside a b 0 (keep a k.1) := by unfold keep; split <;> simp [inside]
  have hb : inside a b 0 (keep b k.2) := by unfold keep; split <;> simp [inside]
  rw [hf _ _ ha hb]

theorem relation [Fintype Γ] [Fintype W] [Fintype I] (h : S.Three v)
    (a b : I → W) (p : I → Probe) (z : I → ℤ)
    (eqn : ∀ g, ∑ i, z i * S.test (a i) (b i) (p i) g = 0) :
    ∑ i, z i • v (S.test (a i) (b i) (p i)) = 0 := by
  let A : I × Slot → W := fun k => keep (a k.1) k.2.1
  let B : I × Slot → W := fun k => keep (b k.1) k.2.2
  let Z : I × Slot → ℤ := fun k => z k.1 * weight (p k.1) k.2
  have eq₄ : ∀ g, ∑ k, Z k * S.cell (A k) (B k) g = 0 := by
    intro g
    have eq := eqn g
    simp only [S.splitTest, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul (α := ℤ), Int.cast_id,
      Finset.mul_sum, ← mul_assoc] at eq
    rw [Fintype.sum_prod_type]
    exact eq
  have lifted := grouping S _ (toLocal h) A B Z eq₄
  rw [Fintype.sum_prod_type] at lifted
  simp only [onTest h, Finset.smul_sum, smul_smul]
  exact lifted

end CubeRelations.Signs
