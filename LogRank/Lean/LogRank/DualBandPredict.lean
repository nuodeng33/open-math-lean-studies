module

public import LogRank.DualBandTable

/-! In a hard restriction the changed cells and a label colouring are known when selecting the coordinates. New bit values need not yet be known. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Abundant

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem common {E : Matrix X Y ℝ} (h : Limits f p t)
    (he : 128*t*nnz E ≤ Fintype.card X*Fintype.card Y) (hc : 8*l+3 ≤ p)
    (hd : 3 ≤ d) (hx : (4+height t)*(d+1) ≤ l) (hz : z+3 ≤ 5*l)
    [Fintype I] (a : Y → I) (hi : Fintype.card I ≤ 2^z) :
    ∃ (u : Fin (d+1) ↪ X) (i : I) (L : (Fin (d+1) → Bool) ↪ Y),
      (∀ w, a (L w) = i) ∧ (∀ w j, E (u j) (L w) = 0 ∧ f (u j) (L w) = w j) ∧
      ∀ g : X → Y → Bool, (∀ x y, E x y = 0 → f x y = g x y) →
        Values (fun y j => g (u j) y) d ∧ Report (Function.swap g) d := by
  obtain ⟨i,D,W,hD,hw,hE,⟨C⟩⟩ := (h.erasures l E hc he).coloured a (d+1) z 1 hi hz hx
    (by simpa using (Fintype.card_pos (α := Y)))
  have hz' (x) (hx' : x ∈ D) (y) (hy : y ∈ W) : E x y = 0 := by
    simpa [Erasure.mask,hw y hy] using hE x hx' y hy
  have hh : ∃ C : Cube f E (d+1), ∀ w, a (C.labels w) = i := by
    rw [← hD]
    exact ⟨C.one hz',fun w => hw _ (C.inside (w,0))⟩
  obtain ⟨C,hcol⟩ := hh
  refine ⟨C.points,i,C.labels,hcol,fun w j => ⟨C.clear j w,C.reads j w⟩,fun g hg => ?_⟩
  have hp : Complete (Function.swap g) C.points := by
    intro w
    exact ⟨C.labels w,fun j => (hg _ _ (C.clear j w)).symm.trans (C.reads j w)⟩
  have hp' : Complete (fun y j => g (C.points j) y) id := hp
  exact ⟨values hp' (by simp;omega) (by simp),report hp hd⟩

end LogRank.DualBand
