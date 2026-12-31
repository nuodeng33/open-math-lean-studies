import CyclotomicRows
import Mathlib.Data.Fintype.BigOperators

namespace DyadicBit

def obs (r a k : ℕ) : ℤ := 1-2*offset r (a*k)

theorem reflected {r a k i : ℕ} (ha : Odd a) (hk : Odd k)
    (h : k+3^i ≡ 0 [MOD size r]) :
    obs r a k = -sign (bit r a) i := by
  have e := mirror (r := r) (a := a*k) (b := a*3^i)
    (by simpa only [mul_add,mul_zero] using h.mul_left a)
    (ha.mul hk) (ha.mul (Odd.pow (by decide : Odd (3:ℕ))))
  unfold obs offset sign bit
  rw [e]
  ring

theorem shifted {r a k i : ℕ} (h : k ≡ 3^i [MOD size r]) :
    obs r a k = sign (bit r a) i := by
  unfold obs offset sign bit
  rw [h.mul_left a]

theorem multiplier {r a : ℕ} (ha : Odd a) :
    ∃ i < width r, ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ k, Odd k → obs r a k = c * obs r (3^i) k := by
  obtain ⟨i,hi,h⟩ := oddLabel r a ha
  obtain ⟨c,hc⟩ := label ha h
  have refl : ∀ n, modTwo (bit r (3^i)) n = 0 + modTwo (word r) (n+i) := by
    intro n
    unfold modTwo bit word
    rw [bit,one_mul,← pow_add,add_comm i n,zero_add]
  obtain ⟨pos,negate⟩ := compare hc refl
  have hp : Odd ((3:ℕ)^i) := Odd.pow (by decide : Odd (3:ℕ))
  refine ⟨i,hi,?_⟩
  by_cases hz : c=0
  · refine ⟨1,Or.inl rfl,?_⟩
    intro k hk
    obtain ⟨j,e|e⟩ := liftOdd r k hk
    · rw [shifted e,one_mul,shifted e,pos hz]
    · rw [reflected ha hk e,one_mul,reflected hp hk e,pos hz]
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro k hk
    obtain ⟨j,e|e⟩ := liftOdd r k hk
    · rw [shifted e,neg_one_mul,shifted e,negate hz]
    · rw [reflected ha hk e,neg_one_mul,reflected hp hk e,negate hz]

variable {I : Type*} [Fintype I]

def pool (r i : I → ℕ) (z c : I → ℤ) (s j : ℕ) : ℤ :=
  ∑ t, if r t = s ∧ i t = j then z t * c t else 0

theorem readLayer (r i : I → ℕ) (z c : I → ℤ) (hi : ∀ t, i t < width (r t)) (s n : ℕ) :
    layer word (pool r i z c) s n =
      ∑ t, if r t = s then z t * c t * sign (word (r t)) (n+i t) else 0 := by
  unfold layer conv pool
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : r t = s
  · subst s
    simp only [true_and,ite_true,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_range,ite_eq_left (show i t < 2^(r t + 1) from hi t)]
  · simp [h]

theorem readAll (r i : I → ℕ) (z c : I → ℤ) (hi : ∀ t, i t < width (r t)) {top : ℕ}
    (ht : ∀ t, r t < top) (n : ℕ) :
    Total word (pool r i z c) top n =
      ∑ t, z t * (c t * obs (r t) (3^i t) (3^n)) := by
  unfold Total
  simp only [readLayer r i z c hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr (ht t))]
  unfold obs sign word offset bit
  rw [one_mul,← pow_add,add_comm (i t) n,mul_assoc]

/-- From the actual sign sums at all odd labels to the coefficient identities
after matching equal or opposite orientations, simultaneously for all orders. -/
theorem balance (r a : I → ℕ) (z : I → ℤ) {top : ℕ}
    (ht : ∀ t, r t < top) (ha : ∀ t, Odd (a t))
    (hz : ∀ k, Odd k → ∑ t, z t * obs (r t) (a t) k = 0) :
    ∃ (i : I → ℕ) (c : I → ℤ),
      (∀ t, i t < width (r t)) ∧ (∀ t, c t = 1 ∨ c t = -1) ∧
      (∀ t k, Odd k → obs (r t) (a t) k = c t * obs (r t) (3^i t) k) ∧
      (∀ s < top, ∀ j < width s, pool r i z c s j = 0) := by
  choose i hi c hc hall using fun t => multiplier (r := r t) (ha t)
  refine ⟨i,c,hi,hc,hall,mixed ?_⟩
  intro n
  have hp : Odd ((3:ℕ)^n) := Odd.pow (by decide : Odd (3:ℕ))
  rw [readAll r i z c hi ht n]
  conv_lhs =>
    enter [2,t,2]
    rw [← hall t _ hp]
  exact hz _ hp

end DyadicBit
