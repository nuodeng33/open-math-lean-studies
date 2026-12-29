import CubicBound

namespace CubicBlocks

variable {t a b c k : ℤ}

def gain (M : Block) : ℤ := |M 1 0 - M 0 1|

theorem measured (t a b c k : ℤ) : gain (form t a b c k) = 2*side k + 1 := by
  simp only [gain]
  change |t-c+1+k - (t-c-k)| = 2*side k+1
  rw [show t-c+1+k - (t-c-k) = 2*k+1 by ring]
  exact (sideFacts k).2.2

theorem equalityTriples (h : Admits t a b c k)
    (he : side k*(side k+1) = 3*(t-side k)^2) :
    ∃ m : ℤ, m = t-side k ∧
      ((a=m ∧ b=m ∧ c= -2*m) ∨ (b=m ∧ c=m ∧ a= -2*m) ∨
       (c=m ∧ a=m ∧ b= -2*m)) := by
  let m := t-side k
  have p := h.ca
  have q := h.cb
  have r := h.cc
  have s := h.sum
  have x : 0 ≤ m-a := by unfold m; omega
  have y : 0 ≤ m-b := by unfold m; omega
  have z : 0 ≤ m-c := by unfold m; omega
  have e : a*a+a*b+b*b = 3*m^2 :=
    h.quad.trans ((sideFacts k).2.1.symm.trans he)
  have rel : (m-a)*(m-b) + (m-b)*(m-c) + (m-c)*(m-a) = 0 := by
    rw [show c = -a-b by omega]
    linarith
  have xy := mul_nonneg x y
  have yz := mul_nonneg y z
  have zx := mul_nonneg z x
  have xy0 := mul_eq_zero.mp (show (m-a)*(m-b)=0 by omega)
  have yz0 := mul_eq_zero.mp (show (m-b)*(m-c)=0 by omega)
  have zx0 := mul_eq_zero.mp (show (m-c)*(m-a)=0 by omega)
  exact ⟨m,rfl,by omega⟩

theorem five (h : Admits 5 a b c k) (hne : side k ≠ 0) :
    (k=3 ∨ k= -4) ∧
      ((a=2 ∧ b=2 ∧ c= -4) ∨ (b=2 ∧ c=2 ∧ a= -4) ∨
       (c=2 ∧ a=2 ∧ b= -4)) := by
  obtain ⟨hs,hs',_⟩ := firstLarge h hne
  have h3 : side k = 3 := by omega
  obtain ⟨m,h1,h2⟩ := equalityTriples h (by rw [h3]; decide)
  have k3 : k=3 ∨ k= -4 := by unfold side at h3; omega
  exact ⟨k3,by omega⟩

theorem pell (m l : ℤ) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hq : l*(l+1) = 3*m^2) : Admits (l+m) m m (-2*m) l := by
  have s : side l = l := max_eq_left (by omega)
  refine ⟨by omega,by linarith,by omega,by omega,by omega⟩

theorem seven : Valid (form 5 2 2 (-4) 3) 17 ∧ gain (form 5 2 2 (-4) 3) = 7 := by
  exact ⟨build (pell 2 3 (by decide) (by decide) (by decide)),by rw [measured]; decide⟩

theorem optimal {M : Block} {d : ℤ} (h : Valid M d) :
    ∃ l t : ℤ, d = 2+3*t ∧ gain M = 2*l+1 ∧ 0 ≤ l ∧ l ≤ t ∧
        l*(l+1) ≤ 3*(t-l)^2 ∧ (gain M = 1 ∨ (7 ≤ gain M ∧ 17 ≤ d)) := by
  obtain ⟨t,a,b,c,k,rfl,rfl,h1⟩ := classification.mp h
  obtain ⟨hs,hq⟩ := upper h1
  refine ⟨side k,t,rfl,measured ..,(sideFacts k).1,hs,hq,?_⟩
  rw [measured]
  by_cases hp : side k = 0
  · exact Or.inl (by omega)
  obtain ⟨h3,_,h17⟩ := firstLarge h1 hp
  exact Or.inr ⟨by omega,h17⟩

end CubicBlocks
