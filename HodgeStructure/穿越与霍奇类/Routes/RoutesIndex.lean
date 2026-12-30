import RoutesFrame

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {u t i l d' : ℕ} {s : ℤ} {P : V}

structure fit (j a e h t d i l : ℕ) : Prop where
  loc : t = min e a
  floor : j ≤ d
  endpt : e ≤ d
  order : d = max j e
  cap : e ≤ a+t
  meet : d+i = h+t
  main : j+(d-j+(d-j)+(l+i)) = t+t
  gap : h+h-j+l=i

theorem index (lt : j < a) (hh : h = (j+1)/2)
    (lo : h ≤ e) (hi : e ≤ a+j-h) :
    ∃ t d i l, fit j a e h t d i l := by
  let v := min e a
  let w := max j e
  refine ⟨v,w,v+h-w,v+j-h-w,?_⟩
  unfold v w
  constructor <;> omega

theorem support (m : fit j a e h t d i l)
    (hs : f (h+h-j) = 2*s+1) (M : Room V) :
    ∃ P, M.q P = f l * f i * (1+beta a e) ∧
         M.b (aim M s) P = 1+f i*(2+beta a e) :=
  middle s i l a e (by rw [←hs,←f_sum,m.gap]) M

def finish (M : Room V) (a e j t d : ℕ) (P : V) : Row V :=
  ⟨f t, M.mul (f (d-j)) P,tail a e⟩

end Routes
