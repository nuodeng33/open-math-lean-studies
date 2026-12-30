import HurwitzData
namespace Hurwitz

def legal (x : Entry) : Prop :=
  ∃ s ∈ data, x = read s ∨ x = flip (read s)

theorem actual {xs : List Entry} (m : ∀ x ∈ xs, legal x) :
    valid xs := by
  intro a ha
  obtain ⟨r,hr,e⟩ := m a ha
  have k : check r = true := List.all_eq_true.mp table _ hr
  have w := (good_of_check k).2.2
  rcases e with rfl | rfl
  · exact w.1
  · exact w.2

variable {s : List Entry} {p q f a : ℕ}

theorem period (hs : ∀ x ∈ s, legal x)
    (ht : 2 ≤ imag s)
    (rank : p + q + 16 = moved s + 2*f)
    (sig : gap s = (p : ℤ) - q) (dim : a + 3 ≤ s.length) :
    a + 2*f + (p+q)%2 ≤ 2*q+7 :=
  sharp_bound ⟨actual hs,ht,rank,sig⟩ dim

theorem classify (hs : ∀ x ∈ s, legal x)
    (ht : 2 ≤ imag s)
    (rank : 24 = moved s + 2*f)
    (sig : gap s = 0) (dim : 18 ≤ s.length) :
    f = 0 ∧ imag s = 2 ∧ s.length = 18 ∧
      ∀ a ∈ s, a.bias = 0 ∧ a.moved = 1 + 3*a.tag :=
  forced ⟨actual hs, ht, rank, by omega⟩ dim

end Hurwitz
