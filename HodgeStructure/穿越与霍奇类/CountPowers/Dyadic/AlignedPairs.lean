import SignedOrbit

namespace DyadicBit

def oriented (g h : ℕ → ℤ) : Prop := (∀ n, g n = h n) ∨ ∀ n, g n = -h n

theorem twoByTwo {r i j a b a' b' : ℕ} {c e c' e' : F}
    (h : Canonical r a b i j c e) (g : Canonical r a' b' i j c' e')
    (he : c+e = c'+e') : oriented (joint r a b) (joint r a' b') := by
  have u := compare h.1 g.1
  have v := compare h.2 g.2
  by_cases hs : c = c'
  · subst c'
    left
    intro n
    rw [joint,joint,u.1 rfl,v.1 (add_left_cancel he)]
  · have hv : e ≠ e' := by
      intro hx
      subst e'
      exact hs (add_right_cancel he)
    right
    intro n
    rw [joint,joint,u.2 hs,v.2 hv]
    abel

theorem jointSwap (r a b : ℕ) : joint r a b = joint r b a := by
  funext n
  exact add_comm _ _

theorem pairTransfer {r l a b a' b' : ℕ} (ha : Odd a) (hb : Odd b)
    (ha' : Odd a') (hb' : Odd b')
    (hp : ¬same (half r) b a) (hq : ¬same (half l) b' a')
    (h : ∀ n, differing r a b n = differing l a' b' n) :
    r = l ∧ oriented (joint r a b) (joint l a' b') := by
  obtain ⟨i,j,c,e,hij,hj,p⟩ := sortPair ha hb hp
  obtain ⟨i',j',c',e',hi'j',hj',q⟩ := sortPair ha' hb' hq
  have hh : ∀ n, active word r i j (c+e) n = active word l i' j' (c'+e') n :=
    fun n => (represented p n).symm.trans ((h n).trans (represented q n))
  obtain ⟨rfl,rfl,rfl,hv⟩ := unique anti hij hj hi'j' hj' hh
  refine ⟨rfl,?_⟩
  rcases p with p|p <;> rcases q with q|q
  · exact twoByTwo p q hv
  · rw [jointSwap r a' b']
    exact twoByTwo p q hv
  · rw [jointSwap r a b]
    exact twoByTwo p q hv
  · rw [jointSwap r a b,jointSwap r a' b']
    exact twoByTwo p q hv

theorem noConstant {r a u : ℕ} (ha : Odd a) (hu : Odd u) (hn : ¬same (half r) u 1) :
    ¬∃ s, ∀ n, differing r a (u*a) n = s := by
  obtain ⟨i,j,c,e,hij,hj,p⟩ := sortPair ha (hu.mul ha) (different ha hn)
  rintro ⟨s,h⟩
  exact varying anti (c+e) hij hj ⟨s, fun n => (represented p n).symm.trans (h n)⟩

def totalWeight (r a b k : ℕ) : ℤ :=
  (1-2*(if a*k % size r < half r then 0 else 1 : ℤ)) +
  (1-2*(if b*k % size r < half r then 0 else 1 : ℤ))

theorem liftOdd (r k : ℕ) (hk : Odd k) :
    ∃ i, same (size r) k (3^i) := by
  obtain ⟨i,_,hi⟩ := oddLabel r k hk
  rcases lifted (by unfold half;have := dim r;omega) hi with h|h
  · exact ⟨i,h⟩
  · exact ⟨_,changeRight h (phaseShift r i)⟩

theorem conjugate {r a b k i : ℕ} (ha : Odd a) (hb : Odd b) (hk : Odd k)
    (h : k+3^i ≡ 0 [MOD size r]) :
    totalWeight r a b k = -joint r a b i := by
  have t (x : ℕ) (hx : Odd x) := mirror
    (r := r) (a := x*k) (b := x*3^i)
    (by simpa only [mul_add,mul_zero] using h.mul_left x)
    (hx.mul hk) (hx.mul (Odd.pow (by decide : Odd (3:ℕ))))
  unfold totalWeight joint sign bit
  rw [t a ha,t b hb]
  ring

theorem positive {r a b k i : ℕ} (h : k ≡ 3^i [MOD size r]) :
    totalWeight r a b k = joint r a b i := by
  unfold totalWeight joint sign bit
  rw [h.mul_left a,h.mul_left b]

theorem alignment {r l a u a' u' : ℕ}
    (ha : Odd a) (hu : Odd u) (hn : ¬same (half r) u 1)
    (ha' : Odd a') (hu' : Odd u') (hn' : ¬same (half l) u' 1)
    (h : ∀ n, differing r a (u*a) n = differing l a' (u'*a') n) :
    r = l ∧
      ((∀ k, Odd k → totalWeight r a (u*a) k = totalWeight l a' (u'*a') k) ∨
       (∀ k, Odd k → totalWeight r a (u*a) k = -totalWeight l a' (u'*a') k)) := by
  obtain ⟨rfl,hw⟩ := pairTransfer ha (hu.mul ha) ha' (hu'.mul ha')
    (different ha hn) (different ha' hn') h
  refine ⟨rfl,?_⟩
  rcases hw with hw|hw
  · left
    intro k hk
    obtain ⟨i,e|e⟩ := liftOdd r k hk
    · rw [positive e,positive e,hw]
    · rw [conjugate ha (hu.mul ha) hk e,conjugate ha' (hu'.mul ha') hk e,hw]
  · right
    intro k hk
    obtain ⟨i,e|e⟩ := liftOdd r k hk
    · rw [positive e,positive e,hw]
    · rw [conjugate ha (hu.mul ha) hk e,conjugate ha' (hu'.mul ha') hk e,hw]

theorem mixed {a : ℕ → ℕ → ℤ} {top : ℕ}
    (h : ∀ n, Total word a top n = 0) :
    ∀ r < top, ∀ i < width r, a r i = 0 :=
  simultaneous anti h

end DyadicBit
