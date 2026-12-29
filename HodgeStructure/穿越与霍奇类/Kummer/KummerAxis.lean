import KummerForm

namespace CurveLift

theorem smallSquare (x : ℤ) (h : x^2 < 4) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra! h0
    have : x ≤ -2 := by omega
    nlinarith
  · by_contra! h0
    have : 2 ≤ x := by omega
    nlinarith

theorem tinySquare (x : ℤ) (h : x^2 < 1) : x = 0 := by
  have h0 := smallSquare x (by omega)
  obtain ⟨l,r⟩ := h0
  interval_cases x <;> norm_num at *

theorem residue (k q d : ℤ) (hq : q = 8*k+d^2)
    (l : -1 ≤ d) (r : d ≤ 2) (p : 0 < q) (b : q ≤ 8) :
    (d = 0 ∧ q = 8) ∨ (d ≠ 0 ∧ q = d^2 ∧ q ≤ 4) := by
  interval_cases d <;> norm_num at * <;> omega

theorem findAxis (a u z r s d : ℤ) (hd : d = -14*a+u+3*z+3*(r-s))
    (l : -1 ≤ d) (b : d ≤ 2)
    (p : 0 < cost a u z r s d) (t : cost a u z r s d ≤ 8) :
    d = 0 ∧ a = 0 ∧ u = 0 ∧ s = r + z ∧ r^2+r*z+z^2 = 1 := by
  obtain ⟨ha,hu,hz⟩ := threeBounds a u z r s d hd
  rcases residue _ _ d (show cost a u z r s d =
      8*(u^2+z^2-a*(u+3*z-7*a)+r*s)+d^2 from rfl) l b p t with ⟨e,h⟩|⟨e,h,h'⟩
  · have ea : a = 0 := tinySquare a (by rw [e] at ha h; linarith only [ha,h])
    have eu : u = 0 := by
      have := smallSquare u (by linarith only [hu,t])
      omega
    have es : s = r+z := by omega
    refine ⟨e,ea,eu,es,?_⟩
    rw [e,ea,eu,es] at h
    unfold cost at h
    linarith
  · have eu := tinySquare u (by linarith only [hu,h'])
    have ez := tinySquare z (by linarith only [hz,h'])
    have lt : (4*a-d)^2 < 9 := by linarith only [ha,h']
    have bb : -3 < 4*a-d ∧ 4*a-d < 3 := by
      constructor <;> by_contra! he <;> nlinarith only [lt,he]
    omega

theorem sixVectors (r z : ℤ) (h : r^2+r*z+z^2 = 1) :
    (z = 0 ∧ (r = 1 ∨ r = -1)) ∨ (r = 0 ∧ (z = 1 ∨ z = -1)) ∨
    (r = -z ∧ (z = 1 ∨ z = -1)) := by
  obtain ⟨u,v⟩ := smallSquare r (by nlinarith only [h, sq_nonneg (r+2*z)])
  obtain ⟨k,l⟩ := smallSquare z (by nlinarith only [h, sq_nonneg (2*r+z)])
  interval_cases r <;> interval_cases z <;> norm_num at *

end CurveLift
