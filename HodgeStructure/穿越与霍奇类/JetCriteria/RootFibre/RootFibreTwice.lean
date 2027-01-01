import RootFibreScale

namespace RootFibre

variable {K : Type*} [Field K] [CharZero K]

def Twice (i z a b A B x y : K) : Prop :=
  let X := dx (i / z) a b x
  let Y := dy (i / z) b x y
  On A B X Y ∧ X ≠ 0 ∧
  dx (i * z) A B X = tangentX a b x y ∧
  dy (i * z) B X Y = minusTangentY a b x y ∧
  On a b (tangentX a b x y) (minusTangentY a b x y)

theorem twice_of_turn {i z a c x y : K} (hi : i ^ 2 = -(1/2 : K)) (hz : z ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : On a (splitB a c) x y) :
    Twice i z a (splitB a c) (a / z ^ 2) (splitB (a / z ^ 2) (-c / z ^ 4)) x y := by
  obtain ⟨hr, hrs⟩ := scales hi hz
  obtain ⟨ha, hb⟩ := coefficients a c hi hz
  unfold Twice
  dsimp only
  rw [hb, ha]
  have h₁ := land (i/z) hx h
  have h₂ := first_nonzero hr hx hy h
  have h₃ := x_composed hr hrs hx hy h
  have h₄ := y_composed hr hrs hx hy h
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  have h₅ := land (i*z) h₂ h₁
  rw [h₃, h₄, show da (i*z) (da (i/z) a) = a from by
    calc
      _ = 4 * (i/z * (i*z))^2 * a := by unfold da; ring
      _ = a := by rw [hrs]; ring,
    show db (i*z) (da (i/z) a) (db (i/z) a (splitB a c)) = splitB a c from by
      calc
        _ = 16 * (i/z * (i*z))^4 * splitB a c := by unfold da db; ring
        _ = splitB a c := by rw [hrs]; ring] at h₅
  exact h₅

end RootFibre
