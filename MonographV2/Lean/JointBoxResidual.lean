import BoxFixedPoint

/-! A simultaneous zero and parameter constraint in a rectangular chart. -/
open Set
namespace ChapterSixVolume
noncomputable section

variable {m n : ℕ}

abbrev Join := Fin (m + n) → ℝ

def leftPart (x : Join (m := m) (n := n)) (i : Fin m) : ℝ := x (Fin.castAdd n i)
def rightPart (x : Join (m := m) (n := n)) (i : Fin n) : ℝ := x (Fin.natAdd m i)

def pack (a : Fin m → ℝ) (b : Fin n → ℝ) : Join (m := m) (n := n) :=
  @Fin.addCases m n (fun _ => ℝ) a b

theorem left_pack (a : Fin m → ℝ) (b : Fin n → ℝ) :
    leftPart (m := m) (n := n) (pack a b) = a := by
  funext i
  simp only [leftPart, pack, Fin.addCases_left]

theorem right_pack (a : Fin m → ℝ) (b : Fin n → ℝ) :
    rightPart (m := m) (n := n) (pack a b) = b := by
  funext i
  simp only [rightPart, pack, Fin.addCases_right]

def jointStep (B : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : Join (m := m) (n := n) → Fin m → ℝ)
    (req : Join (m := m) (n := n) → Fin n → ℝ)
    (x : Join (m := m) (n := n)) : Join (m := m) (n := n) :=
  pack (leftPart (m := m) (n := n) x - B (f x)) (req x)

theorem joint_residual_exists {lo hi : Join (m := m) (n := n)}
    (hw : ∀ i, lo i < hi i)
    (B : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hB : Function.Injective B)
    (f : Join (m := m) (n := n) → Fin m → ℝ)
    (req : Join (m := m) (n := n) → Fin n → ℝ)
    (hc : Continuous (jointStep B f req))
    (hm : MapsTo (jointStep B f req) (RealBox lo hi) (RealBox lo hi)) :
    ∃ x ∈ RealBox lo hi, f x = 0 ∧ rightPart (m := m) (n := n) x = req x := by
  obtain ⟨x, hx, hfix⟩ := interval_box_fixed_point hw _ hc hm
  have hl := congrArg (@leftPart m n) hfix
  have hr := congrArg (@rightPart m n) hfix
  rw [jointStep, left_pack] at hl
  rw [jointStep, right_pack] at hr
  refine ⟨x, hx, hB ?_, hr.symm⟩
  rw [map_zero]
  exact sub_eq_self.mp hl

#print axioms joint_residual_exists
end
end ChapterSixVolume
