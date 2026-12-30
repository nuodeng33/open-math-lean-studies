import RoutesMeet

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {u t i l d' : ℕ} {s : ℤ} {P : V}

theorem final_period (m : fit j a e h t d i l)
    (b : M.b (aim M s) P = 1+f i*(2+beta a e)) :
    period M a j (finish M a e j t d P) e := by
  obtain ⟨z,hz,q⟩ := lead a e
  have hr : read a (finish M a e j t d P) = f e * z := by
    simp only [read,finish,m.loc,q]
  intro c
  constructor
  · intro y
    have u := y.1
    rw [hr] at u
    have v := polar c y ⟨f h,aim M s,0⟩
    rw [meeting m b] at v
    exact exact_dvd v u hz
  · intro y
    refine ⟨?_,?_,?_⟩
    · rw [hr]
      exact dvd_mul_of_dvd_left y _
    · simp only [finish,←f_sum]
      exact dvd_trans y (f_le m.cap)
    · intro w
      simp only [finish,M.bm,←mul_assoc,←f_sum,Nat.add_sub_of_le m.floor]
      exact dvd_mul_of_dvd_left (dvd_trans y (f_le m.endpt)) _

theorem final_apart (M : Room V) (h a e j t d : ℕ) (s : ℤ) (P : V) :
    apart M ⟨f h,aim M s,0⟩ (finish M a e j t d P) := by
  intro c r _ g u
  have hr := (five.dvd_or_dvd (show (5:ℤ) ∣ r*tail a e by
    simpa [finish] using g)).resolve_right (tail_unit a e)
  obtain ⟨v,w⟩ := (split_aim M s).2
  have q := u v
  dsimp only at q
  rw [w] at q
  exact ⟨two_unit ((dvd_add_left (dvd_mul_of_dvd_left hr _)).mp q),hr⟩

end Routes
