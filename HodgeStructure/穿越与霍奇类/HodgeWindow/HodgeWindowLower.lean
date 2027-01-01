import HodgeWindowString

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B]

variable {P : Frame A} {Q : Frame B}

theorem kill_low (D : Lower P Q) (j n : ℕ) (hj : P.bound < n + j)
    {x : A} (hx : x ∈ P.wt (-(n : ℤ))) : D.f x = 0 := by
  induction j generalizing n x with
  | zero => rw [P.low (by omega) hx, map_zero]
  | succ j ih =>
    obtain ⟨y, hy, he⟩ := rise_two P n hx
    have hz := ih (n+2) (by omega) hy
    have hs : Q.L^[n+1] (D.f x) = 0 := by
      rw [← commute D.f P Q D.link, ← he, commute D.f P Q D.link, hz, iter_zero]
    have hm := D.grade hx
    rw [show -(n : ℤ) - D.delta = -((n + D.delta : ℕ) : ℤ) by omega] at hm
    have ha := D.pos
    exact detect_early Q (n+1) (n + D.delta) (by omega) hm hs

/-- A strictly degree-lowering differential which commutes with the
Lefschetz action vanishes on each homogeneous vector. -/
theorem kill (D : Lower P Q) {i : ℤ} {x : A} (hx : x ∈ P.wt i) : D.f x = 0 := by
  cases i with
  | ofNat n =>
    obtain ⟨y,hy,rfl⟩ := P.cover n hx
    rw [commute D.f P Q D.link, kill_low D (P.bound+1) n (by omega) hy, iter_zero]
  | negSucc n =>
    exact kill_low D (P.bound+1) (n+1) (by omega) hx

end HodgeWindow
