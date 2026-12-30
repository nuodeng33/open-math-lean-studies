import RoutesConflict

namespace Routes

abbrev Four := ℤ × ℤ × ℤ × ℤ

def norm4 : Four → ℤ
  | (x,y,z,w) => x^2-y^2-z^2-w^2

def dot4 : Four → Four → ℤ
  | (x,y,z,w), (i,j,k,l) => 2*(x*i-y*j-z*k-w*l)

def act4 (a : ℤ) : Four → Four
  | (x,y,z,w) => (a*x,a*y,a*z,a*w)

theorem detect4 (x : Four) (h : ∀ y, (5:ℤ) ∣ dot4 x y) : ∃ z, x=act4 5 z := by
  rcases x with ⟨a,b,c,d⟩
  have ha := h (1,0,0,0)
  have hb := h (0,-1,0,0)
  have hc := h (0,0,-1,0)
  have hd := h (0,0,0,-1)
  simp [dot4] at ha hb hc hd
  obtain ⟨a',rfl⟩ : (5:ℤ) ∣ a := by omega
  obtain ⟨b',rfl⟩ : (5:ℤ) ∣ b := by omega
  obtain ⟨c',rfl⟩ : (5:ℤ) ∣ c := by omega
  obtain ⟨d',rfl⟩ : (5:ℤ) ∣ d := by omega
  exact ⟨(a',b',c',d'),rfl⟩

def example4 : Room Four where
  q := norm4
  b := dot4
  zero := (0,0,0,0)
  mul := act4
  sub i j k l := (i,j,k,l)
  q0 := by decide
  b0 y := by simp [dot4]
  symm x y := by simp [dot4]; ring
  qm c x := by simp [norm4,act4]; ring
  bm c x y := by simp [dot4,act4]; ring
  nd := detect4
  qs _ _ _ _ := rfl
  bs _ _ _ _ _ _ _ _ := rfl

end Routes
