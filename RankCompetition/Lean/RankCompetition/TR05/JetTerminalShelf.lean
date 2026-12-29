module

public import RankCompetition.TR05.JetTerminalShelfSeed

/-!
Place the receiver's own axes at the high end of the grid. The preceding
block uses the next s columns, leaving the first L columns available below
row a-j for the terminal observation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

open Circuit

namespace Shelf
variable {a b s j L v : ℕ} {ha : 0 < a} {hb : 0 < b}

theorem apart (hj : j < a) (hl : L+s+j = b) (x : Fin a) (t : Fin b)
    (ho : axes (late ha) (late hb) j x t)
    (hp : rect (early ha 0) (early hb L) (a-j) s x t) : False := by
  rcases ho with h | h
  · exact opposite (by omega) hp.1 h
  · exact opposite (by omega) hp.2 h

theorem outside (hl : L+s+j = b) (x : Fin a) (t : Fin b)
    (h : axes (late ha) (late hb) j x t ∨ rect (early ha 0) (early hb L) (a-j) s x t) :
    a-j ≤ x.val ∨ L ≤ t.val := by
  rcases h with (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) | ⟨_,p,hp,rfl⟩
  · left
    dsimp only [late]
    omega
  · right
    dsimp only [late]
    omega
  · right
    dsimp only [early]
    rw [Nat.mod_eq_of_lt (by omega : L+p < b)]
    omega

end Shelf

theorem shelf {a b s j L v : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hsa : s < a) (hj : j < a) (hl : L+s+j = b) (he : v = s-(a-j)) (hd : a ≤ s+j) :
    ∃ y w : Seed (Fin a) (Fin b),
      (∀ p < s, upto (dx y) p = basisPoint (early ha 0 p)) ∧
      ∀ {N u : ℕ} {z : Seed (Fin a) (Fin b)} {M : Desk (Fin a) (Fin b) N},
        View N s j u v z y w M →
        Stock (back M) ((a*b-(a-j)*(b-j)) + (if v=0 then s+(s-1)^2 else (a-j)*s))
          (fun x t => a-j ≤ x.val ∨ L ≤ t.val) := by
  refine ⟨Shelf.seed (early ha 0) (early hb L) s, sample (late ha) (late hb) j,
    Shelf.left _ _, ?_⟩
  intro N u z M h
  have hx : Distinct (early ha 0) s := early_distinct (by omega)
  have hy : Distinct (early hb L) s := early_distinct (by omega)
  have h₀ := Shelf.own (late ha) (late hb) h
    (late_distinct (by omega)) (late_distinct (by omega))
  rw [Fintype.card_fin,Fintype.card_fin] at h₀
  have h₁ : Stock (back M) (if v=0 then s+(s-1)^2 else (a-j)*s)
      (rect (early ha 0) (early hb L) (a-j) s) := by
    by_cases hv : v = 0
    · rw [ite_eq_left hv,show a-j=s by omega]
      exact ((Shelf.steps _ _ h).stock hs hx hy).relax (fun _ _ hp => hp.1)
    · rw [ite_eq_right hv]
      exact Shelf.spread _ _ h (by omega) (hx.down (by omega)) hy
  exact (h₀.join h₁ (Shelf.apart hj hl)).relax (Shelf.outside hl)

end RankCompetition.TR05.Jet.Terminal
