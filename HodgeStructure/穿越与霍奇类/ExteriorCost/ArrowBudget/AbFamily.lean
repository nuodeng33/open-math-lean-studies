import AbFixed

namespace ArrowBudget
def rank (d : ℤ) := 2*d*(4*d-3)
def odd (d : ℤ) := 4*d-4+2*(d%2)
def side (d : ℤ) := d*(4*d-3) - (2*d-2+d%2)
def other (d : ℤ) := d*(4*d-3) + (2*d-2+d%2)
def hodge (d : ℤ) := 2 + 2*((3*d-3)/2)
def skip (d : ℤ) := 2*((d-1)/2)

theorem arithmetic (d : ℤ) :
    other d - side d = odd d ∧ rank d = side d + other d ∧
    odd d = hodge d + skip d ∧ odd d = 2*d + 2*skip d := by
  unfold other side odd rank hodge skip
  refine ⟨by ring,by ring,?_,by omega⟩
  have h : d%2 = 0 ∨ d%2 = 1 := by omega
  rcases h with e|e <;> omega

theorem safe {d : ℤ} (D : 2 ≤ d) : 0 ≤ side d ∧ 0 ≤ hodge d ∧ 0 ≤ skip d := by
  unfold side hodge skip
  have h : 5*d ≤ d*(4*d-3) := by nlinarith
  omega

theorem two (d : ℤ) :
     (other d - skip d) - (side d + skip d) = 2*d := by
  have e := (arithmetic d).1
  unfold odd skip at *
  omega

theorem allowed {d : ℤ} (D : 2 ≤ d) (h : ℕ) :
    (∃ L, Fits (side d) (other d) (hodge d) L ∧ L.length = h) ↔
    ∃ n : ℕ, (h:ℤ) = rank d + skip d + 2*n := by
  obtain ⟨g,u,v,_⟩ := arithmetic d
  obtain ⟨x,y,z⟩ := safe D
  have t := spectrum (side d).toNat (hodge d).toNat (skip d).toNat h
  rw [Int.toNat_of_nonneg x,Int.toNat_of_nonneg y,Int.toNat_of_nonneg z] at t
  rw [show other d = side d + hodge d + skip d by omega] at *
  exact t.trans (exists_congr (fun n => by omega))

def groups (d : ℤ) (L : Table) :=
   mass L (tag up) = side d + skip d ∧
   mass L (tag down) = other d - skip d ∧
   mass L (tag cross) = skip d

theorem rigidity {d : ℤ} {L : Table} (F : Fits (side d) (other d) (hodge d) L)
    (H : quarters L) (h : (L.length:ℤ) = rank d + skip d) :
    groups d L ∧ mass L (tag down) - mass L (tag up) = 2*d := by
  obtain ⟨g,u,v,_⟩ := arithmetic d
  obtain ⟨a,b,c⟩ := equality F (by omega) H
  unfold groups
  have h1 := two d
  omega

end ArrowBudget
