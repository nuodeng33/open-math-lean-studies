import ForestCostBoth

namespace ForestCost

def Costs : List Tree → ℤ → Prop
  | [], n => n = 0
  | f::fs, n => ∃ p, Plan f p ∧ Costs fs (n - price p)

def Looks : List Tree → ℤ → Prop
  | [], n => n = 0
  | f::fs, n => ∃ s z, See f s z ∧ Looks fs (n - z)

def value : List Tree → ℤ
  | [] => 0
  | f::fs => price (pick f) + value fs

theorem explicit (fs : List Tree) : Costs fs (value fs) ∧ Looks fs (value fs) := by
  induction fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨s,r⟩ := active f
    have e : value (f::fs) - price (pick f) = value fs := by rw [value]; omega
    refine ⟨⟨_,built f,?_⟩,⟨s,_,r,?_⟩⟩ <;> rw [e]
    · exact ih.1
    · exact ih.2

theorem weak {fs : List Tree} {n z : ℤ} (b : Costs fs n) (v : Looks fs z) :
    z ≤ n := by
  induction fs generalizing n z with
  | nil =>
    simp only [Costs] at b
    simp only [Looks] at v
    omega
  | cons f fs ih =>
    obtain ⟨p,h,t⟩ := b
    obtain ⟨s,y,k,u⟩ := v
    have i := ih t u
    have q := cap k h
    omega

theorem both (fs : List Tree) :
    Costs fs (value fs) ∧ Looks fs (value fs) ∧
    (∀ n, Costs fs n → value fs ≤ n) ∧ (∀ z, Looks fs z → z ≤ value fs) := by
  obtain ⟨p,r⟩ := explicit fs
  exact ⟨p,r,fun _ b => weak b r,fun _ v => weak p v⟩

theorem threshold (fs : List Tree) (n : ℤ) :
    (∃ z, Costs fs z ∧ z ≤ n) ↔ (∀ k, Looks fs k → k ≤ n) := by
  constructor
  · rintro ⟨z,h,i⟩ k v
    exact Int.le_trans (weak h v) i
  · intro h
    have b := both fs
    exact ⟨value fs,b.1,h _ b.2.1⟩

end ForestCost
