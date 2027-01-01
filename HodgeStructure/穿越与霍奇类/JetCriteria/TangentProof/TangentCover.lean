import TangentBlow
namespace TangentCover
open TangentBlow

def excess (l : List Nat) := (l.map (fun a => a-1)).sum

theorem trivial (l : List Nat) (pos : ∀ a ∈ l, a>0)
    (h : excess l = 0) : ∀ a ∈ l, a=1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have p := pos a (by simp)
    have e : a-1 + excess l = 0 := by simpa [excess] using h
    have r := ih (by intro b hb; exact pos b (by simp [hb])) (by omega)
    exact List.forall_mem_cons.mpr ⟨by omega, r⟩

theorem fourCases (d : Data) (l : List Nat) (pos : ∀ a ∈ l, a>0)
    (lower : 4+2*(excess l : Int) ≤ d.k)
    (minimal : (∀ a ∈ l, a=1) → d.k=4) :
    (d.k=4 ∧ ∀ a ∈ l, a=1) ∨
    ((d.k=6 ∨ d.k=7) ∧ excess l=1) ∨
    (d.k=8 ∧ d.pairs.length=0) := by
  obtain ⟨_,h⟩ := d.belowNine
  by_cases he : excess l = 0
  · have e := trivial l pos he
    exact Or.inl ⟨minimal e,e⟩
  · omega

end TangentCover