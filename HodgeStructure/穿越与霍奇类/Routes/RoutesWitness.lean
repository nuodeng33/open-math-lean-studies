import RoutesOne

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem odd (d : ℕ) : ∃ z : ℤ, f d = 2*z + 1 := by
  induction d with
  | zero => exact ⟨0,by decide⟩
  | succ d ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨5*z+2,by rw [f_sum,hz,show f 1 = 5 by decide]; ring⟩

theorem gauss (d : ℕ) : ∃ z w : ℤ, z^2+w^2=f d := by
  induction d with
  | zero => exact ⟨1,0,by decide⟩
  | succ d ih =>
    obtain ⟨z,w,hz⟩ := ih
    exact ⟨2*z-w,z+2*w,by rw [f_sum,show f 1 = 5 by decide,←hz]; ring⟩

theorem two_axes (M : Room V) (d : ℕ) :
    ∃ n : V, M.q n = f d ∧ ∃ v, M.b n v = 2 := by
  obtain ⟨s,hs⟩ := odd d
  refine ⟨M.sub (s+1) s 0 0,?_,M.sub 1 1 0 0,?_⟩
  · rw [M.qs,hs]; ring
  · rw [M.bs]; ring

theorem two_unit {c : ℤ} (q : 5 ∣ c * 2) : 5 ∣ c :=
  (five.dvd_or_dvd q).resolve_right (by decide)

end Routes
