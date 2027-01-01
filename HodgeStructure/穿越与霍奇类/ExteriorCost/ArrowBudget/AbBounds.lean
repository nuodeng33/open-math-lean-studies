import AbSharp

namespace ArrowBudget

theorem order (L : Table) (s : Step) (h : s ∈ L) (g : mass L fine = 0) :
    (s.1 < s.2 ∧ (1/2 < s.1 ↔ 1/2 < s.2)) ∨ (s.2 ≤ 1/2 ∧ 1/2 < s.1) := by
  have r := (clean L).2.mp g s h
  unfold fine degree flow cut at r
  split_ifs at r <;> first | omega | (left; constructor <;> tauto) | (right; constructor <;> linarith)

theorem forced {d : ℤ} {L : Table} (h : Fits (side d) (other d) (hodge d) L)
    (k : (L.length : ℤ) = rank d + skip d) (s : Step) (e : s ∈ L) :
    (s.1 < s.2 ∧ (1/2 < s.1 ↔ 1/2 < s.2)) ∨ (s.2 ≤ 1/2 ∧ 1/2 < s.1) := by
  have t := price h
  obtain ⟨a,b,c,_⟩ := arithmetic d
  exact order L s e (by omega)

def modelH (d : ℤ) := model (side d).toNat (hodge d).toNat (skip d).toNat 0

theorem prepared {d : ℤ} (D : 2 ≤ d) :
    Fits (side d) (other d) (hodge d) (modelH d) ∧ quarters (modelH d) ∧
    ((modelH d).length:ℤ) = rank d + skip d := by
  obtain ⟨x,y,z⟩ := safe D
  obtain ⟨a,b,c,_⟩ := arithmetic d
  have H := build (side d).toNat (hodge d).toNat (skip d).toNat 0
  rw [Int.toNat_of_nonneg x,Int.toNat_of_nonneg y,Int.toNat_of_nonneg z] at H
  rw [show side d + hodge d + skip d = other d by omega] at H
  refine ⟨H,?_,?_⟩
  · intro s e
    simp only [modelH,model,block,List.mem_append,List.mem_replicate] at e
    have T : s = up ∨ s = down ∨ s = cross ∨ s = back := by tauto
    rcases T with rfl|rfl|rfl|rfl <;> simp [up,down,cross,back,qtr]
  · rw [modelH,size]
    omega

theorem optimum {d : ℤ} (D : 2 ≤ d) :
    Fits (side d) (other d) (hodge d) (modelH d) ∧ terms d (modelH d) ∧
      ∀ L, Fits (side d) (other d) (hodge d) L → (modelH d).length ≤ L.length := by
  obtain ⟨F,H,sz⟩ := prepared D
  refine ⟨F,ledger F H sz,?_⟩
  intro L h
  have hx := lower h
  obtain ⟨a,b,c,_⟩ := arithmetic d
  omega

end ArrowBudget
