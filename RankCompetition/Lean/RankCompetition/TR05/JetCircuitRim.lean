module

public import RankCompetition.TR05.JetCircuitFirstTwo

/-!
Count the two arms first and postpone all diagonal columns of the secondary source.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}


variable {x : ℕ → A} {y : ℕ → B} {W : Space A B}

def rim (x : ℕ → A) (y : ℕ → B) (s : ℕ) : Region A B :=
  fun a b => rect x y (s+1) (s+1) a b ∧ (a=x s ∨ b=y s)

theorem rim_rank [Fintype A] [Fintype B] (hx : Distinct x (s+1)) (hy : Distinct y (s+1))
    (he : ∀ j < s+1, unitCell (x s) (y j) ∈ W)
    (hf : ∀ i < s, unitCell (x i) (y s) ∈ W) :
    Stock W (1+2*s) (rim x y s) := by
  have h₁ : Stock W (1*(s+1)) (fun a b => a=x s ∧ band y (s+1) b) := by
    have h := rect_rank (k:=1) (x:=fun _ => x s) (fun _ _ _ _ _ => by omega)
      hy (fun _ _ => he)
    exact h.relax (fun _ _ ⟨⟨_,_,h⟩,k⟩ => ⟨h.symm,k⟩)
  have h₂ : Stock W (s*1) (fun a b => band x s a ∧ b=y s) :=
    (rect_rank (l:=1) (y:=fun _ => y s) (hx.down (by omega : s ≤ s+1))
      (fun _ _ _ _ _ => by omega) (fun i hi _ _ => hf i hi)).relax
        (fun _ _ ⟨k,_,_,h⟩ => ⟨k,h.symm⟩)
  rw [show 1+2*s=1*(s+1)+s*1 by omega]
  apply (h₁.join h₂ (by rintro _ _ ⟨rfl,_⟩ ⟨h,_⟩;exact avoid_last hx h)).relax
  rintro a b (⟨rfl,h⟩|⟨h,rfl⟩)
  · exact ⟨⟨band.last,h⟩,Or.inl rfl⟩
  exact ⟨⟨h.grow,band.last⟩,Or.inr rfl⟩

namespace Layout
variable {L : Layout I} {z : I → Seed A B} {i j : I} [Fintype A] [Fintype B]

theorem Seen.rim (h : L.Seen z j W) (hz : z i = sample x y (L.s i))
    (he : L.extra i = true) (ht : L.side i = j) (hx : Distinct x (L.s i+1))
    (hy : Distinct y (L.s i+1)) :
    Stock W (1+2*L.s i) (Circuit.rim x y (L.s i)) := by
  apply rim_rank hx hy
  · intro k hk
    rcases (show k < L.s i ∨ k = L.s i by omega) with h₁|rfl
    · have hu := h.sendY i he ht k h₁
      rw [hz,read_y _ _ h₁] at hu
      rw [← at_cell]
      exact hu
    exact h.atom_in hz he
  intro k hk
  have hw := h.sendX i he ht k hk
  rw [hz,read_x _ _ hk] at hw
  rw [← at_cell]
  exact hw

end Layout

end Circuit

end RankCompetition.TR05.Jet
