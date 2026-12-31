import AlignedPairs

namespace DyadicBit

def first (r x : ℕ) : ℕ :=
  x % size r + ((half r - 1)*x) % size r

def offset (r x : ℕ) : ℤ := if x % size r < half r then 0 else 1

def row (r a u k : ℕ) : ℕ := first r (a*k) + first r (u*a*k)

def halfRank (r a u k : ℕ) : Prop := row r a u k = 2 * size r

theorem allowed {r x : ℕ} (hx : Odd x) :
    x % size r ≠ half r := by
  have ho := Nat.odd_iff.mp (oddResidue (m := half r) hx)
  unfold size half at *
  omega

theorem counts {r x : ℕ} (hx : Odd x) :
    (first r x = half r ∧ offset r x = 0) ∨
    (first r x = 3*half r ∧ offset r x = 1) := by
  have hs := upperResidue r x
  have hn := allowed (r := r) hx
  have ho : Odd (x%size r) := oddResidue hx
  have e := oddProduct (by unfold half;have := dim r;omega : 2 ≤ half r) ho hs hn
  change (half r-1) * (x%size r) % size r = _ at e
  rw [Nat.mul_mod_mod] at e
  unfold first offset
  rw [e]
  split <;> omega

theorem weightFormula {r a u k : ℕ} (ha : Odd a) (hu : Odd u) (hk : Odd k) :
    2 * (row r a u k : ℤ) = size r * (4 - totalWeight r a (u*a) k) := by
  change _ = (size r : ℤ) * (4 - ((1-2*offset r (a*k)) + (1-2*offset r (u*a*k))))
  unfold row size
  rcases counts (r := r) (ha.mul hk) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases counts (r := r) ((hu.mul ha).mul hk) with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
      rw [h₁,h₂,h₃,h₄] <;> push_cast <;> ring

theorem oneBit (x y : F) : (x = 1 ↔ y = 1) → x = y := by
  exact (by decide : ∀ a b : F, (a = 1 ↔ b = 1) → a = b) x y

theorem mixedRow {r a u : ℕ} (ha : Odd a) (hu : Odd u) (n : ℕ) :
    halfRank r a u (3^n) ↔ differing r a (u*a) n = 1 := by
  have hk : Odd ((3:ℕ)^n) := Odd.pow (by decide : Odd (3:ℕ))
  have hh : 0 < half r := by unfold half;have := dim r;omega
  change first r (a*3^n) + first r (u*a*3^n) = 2 * (2 * half r) ↔
    (offset r (a*3^n) : F) + (offset r (u*a*3^n) : F) = 1
  rcases counts (r := r) (ha.mul hk) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases counts (r := r) ((hu.mul ha).mul hk) with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    rw [h₁,h₂,h₃,h₄] <;> norm_num [double] <;> try omega
  exact iff_of_false (by omega) (by decide)

theorem both {r a u : ℕ} (ha : Odd a) (hu : Odd u)
    (hn : ¬same (half r) u 1) :
    (∃ n, halfRank r a u (3^n)) ∧ (∃ n, ¬halfRank r a u (3^n)) := by
  constructor
  · by_contra! h
    apply noConstant ha hu hn
    refine ⟨0,fun n => oneBit _ _ ?_⟩
    rw [← mixedRow ha hu]
    simp [h n]
  · by_contra! h
    exact noConstant ha hu hn ⟨1,fun n => (mixedRow ha hu n).mp (h n)⟩

theorem matching {r l a u a' u' : ℕ}
    (ha : Odd a) (hu : Odd u) (hn : ¬same (half r) u 1)
    (ha' : Odd a') (hu' : Odd u') (hn' : ¬same (half l) u' 1)
    (h : ∀ k, Odd k → (halfRank r a u k ↔ halfRank l a' u' k)) :
    r = l ∧ ((∀ k, Odd k → row r a u k = row l a' u' k) ∨
      (∀ k, Odd k → row r a u k + row l a' u' k = 4*size r)) := by
  have he : ∀ n, differing r a (u*a) n = differing l a' (u'*a') n := by
    intro n
    apply oneBit
    rw [← mixedRow ha hu,← mixedRow ha' hu']
    exact h _ (Odd.pow (by decide : Odd (3:ℕ)))
  obtain ⟨rfl,p⟩ := alignment ha hu hn ha' hu' hn' he
  refine ⟨rfl,?_⟩
  rcases p with p|p
  · left
    intro k hk
    have h₁ := weightFormula (r := r) ha hu hk
    have h₂ := weightFormula (r := r) ha' hu' hk
    rw [p k hk] at h₁
    omega
  · right
    intro k hk
    have h₁ := weightFormula (r := r) ha hu hk
    have h₂ := weightFormula (r := r) ha' hu' hk
    rw [p k hk] at h₁
    have hsum := congrArg₂ (· + ·) h₁ h₂
    rw [← mul_add (size r : ℤ),show 4 - -totalWeight r a' (u'*a') k +
      (4 - totalWeight r a' (u'*a') k) = 8 by ring] at hsum
    omega

end DyadicBit
