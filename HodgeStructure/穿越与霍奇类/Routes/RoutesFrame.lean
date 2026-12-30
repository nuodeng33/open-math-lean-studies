import RoutesLeading

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

def aim (M : Room V) (s : ℤ) : V := M.sub (s+1) s 0 0

theorem split_aim (M : Room V) (s : ℤ) :
    M.q (aim M s) = 2*s+1 ∧ ∃ v, M.b (aim M s) v = 2 := by
  exact ⟨by rw [aim,M.qs]; ring,M.sub 1 1 0 0,by rw [aim,M.bs]; ring⟩

theorem trim (s : ℤ) (D L B y c d : ℤ)
    (u : (2*s+1)*L=D) (v : 2*y=1+D*B) (w : c^2+d^2=L)
    (M : Room V) :
    let P := M.sub (L*(s+1)+y) (L*s+y) c d
    M.q P = L*D*(1+B) ∧ M.b (aim M s) P = 1+D*(2+B) := by
  dsimp only
  constructor
  · rw [M.qs]
    linear_combination L*u + L*v - w
  · rw [aim,M.bs]
    linear_combination 2*u + v

theorem middle (s : ℤ) (i l a e : ℕ)
    (h : (2*s+1)*f l=f i) (M : Room V) :
    ∃ P, M.q P = f l * f i * (1+beta a e) ∧
         M.b (aim M s) P = 1+f i*(2+beta a e) := by
  obtain ⟨z,hz⟩ := odd i
  obtain ⟨x,hx⟩ := take_two a e
  obtain ⟨c,d,w⟩ := gauss l
  refine ⟨_,trim s _ _ _ (2*z*x+z+x+1) c d h ?_ w M⟩
  rw [hz,hx]; ring

end Routes
