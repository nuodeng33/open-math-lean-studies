import ForestCostTree

namespace ForestCost

theorem cap {f : Tree} {p : Pair} {s : Bool} {z : ℤ} (hs : See f s z) (hp : Plan f p) :
    z ≤ price p := by
  have l := observation hs hp
  unfold price size
  cases s <;> simp [signed] at l <;> omega

theorem active (f : Tree) : ∃ s, See f s (price (pick f)) := by
  let s := decide (0 ≤ (pick f).rest)
  have e : signed s (pick f).rest = size (pick f).rest := by
    by_cases h : 0 ≤ (pick f).rest <;> simp [s,signed,size,h] <;> omega
  refine ⟨s,?_⟩
  unfold price
  rw [← e]
  exact attain f s

theorem max_at (f : Tree) {s : Bool} {z : ℤ} (hs : See f s z) :
    z ≤ price (pick f) := cap hs (built f)

theorem min_at (f : Tree) {p : Pair} (hp : Plan f p) :
    price (pick f) ≤ price p := by
  obtain ⟨_,z⟩ := active f
  exact cap z hp

theorem saddle (f : Tree) :
    ∃ p s, Plan f p ∧ See f s (price p) ∧
     (∀ z t, See f t z → z ≤ price p) ∧
     (∀ q, Plan f q → price p ≤ price q) := by
  obtain ⟨s,h⟩ := active f
  exact ⟨pick f,s,built f,h,fun _ _ h' => max_at f h',fun _ h' => min_at f h'⟩

theorem compare (f : Tree) (n : ℤ) :
    (∃ p, Plan f p ∧ price p ≤ n) ↔ (∀ s z, See f s z → z ≤ n) := by
  obtain ⟨p,s,hp,hs,_,_⟩ := saddle f
  constructor
  · rintro ⟨q,hq,t⟩ b w g
    exact Int.le_trans (cap g hq) t
  · intro h
    exact ⟨p,hp,h s _ hs⟩

end ForestCost
