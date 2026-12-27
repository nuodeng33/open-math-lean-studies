module

public import RankCompetition.NR01.TransferNineCoordinates
public import RankCompetition.NR01.TransferNineCatalogue

/-! A pair of slices can be read in one coordinate system
using two lists and one relative permutation. Each list
exhausts exactly the vertex supports on its side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W U : Submodule ℝ Vector} {b c : Vector}

def Represents (W : Submodule ℝ Vector) (b : Vector) (p : Equiv.Perm Label)
    (A : List ℕ) : Prop :=
  ∀ m : ℕ, m ∈ A ↔ ∃ x : Points W b, supportCode p x = m

theorem Represents.move {q : Equiv.Perm Label} {A : List ℕ}
    (h : Represents W b q A) (p : Equiv.Perm Label) :
    Represents W b p (A.map (rearrange (action (q.symm.trans p)))) := by
  intro m
  rw [List.mem_map]
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨x,rfl⟩ := (h _).mp hn
    exact ⟨x,(support_move p q x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨supportCode q x,(h _).mpr ⟨x,rfl⟩,support_move p q x⟩

theorem generic_pair (hg : Generic W b) (hr : NoRay W) (hd : finrank ℝ W = 5)
    (hc : 25 ≤ Fintype.card (Points W b))
    (hg' : Generic U c) (hr' : NoRay U) (hd' : finrank ℝ U = 5)
    (hc' : 25 ≤ Fintype.card (Points U c)) :
    ∃ (p q : Equiv.Perm Label) (A B : List ℕ), A ∈ roster ∧ B ∈ roster ∧
      Represents W b p A ∧ Represents U c p (B.map (rearrange (action q))) := by
  obtain ⟨p,A,ha,hp⟩ := generic_relabel hg hr hd hc
  obtain ⟨q,B,hb,hq⟩ := generic_relabel hg' hr' hd' hc'
  exact ⟨p,q.symm.trans p,A,B,ha,hb,hp,Represents.move (q := q) (A := B) (W := U) (b := c) hq p⟩

end RankCompetition.NR01.Odd.Nine
