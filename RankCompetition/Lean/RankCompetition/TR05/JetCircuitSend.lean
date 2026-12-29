module

public import RankCompetition.TR05.JetCircuitView

/-!
The main and secondary contributions, with one unoccupied corner available on unsplit blocks.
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

namespace Layout
variable {L : Layout I} {z : I → Seed A B} {i j : I} {W : Space A B}
  {x : ℕ → A} {y : ℕ → B} [Fintype A] [Fintype B] (h : L.Seen z j W)

def port (L : Layout I) (i : I) (x : ℕ → A) (y : ℕ → B) : Region A B :=
  fun a b => rect x y (L.size i) (L.size i) a b ∧
    (L.extra i = false → L.bypass i = false → 2 ≤ L.s i →
      a = x (L.size i - 1) → b ≠ y (L.size i - 1))

include h

theorem Seen.source (hz : z i = sample x y (L.s i)) (hh : 0 < L.s i)
    (hn : L.bypass i = true → L.extra i = false) (ht : L.main i = j)
    (hx : Distinct x (L.size i)) (hy : Distinct y (L.size i)) :
    Stock W (L.size i + L.primary i) (L.port i x y) := by
  by_cases hb : L.bypass i = true
  · have he := hn hb
    have hu : L.size i = L.s i := by simp [size,he]
    rw [hu] at hx hy
    have h₀ := diag_stock hx hy (h.diag_in hz)
    rw [hu,primary,ite_eq_left hb,add_zero]
    exact h₀.relax (fun _ _ hr => ⟨by rwa [hu],fun _ he' => False.elim (by simp [hb] at he')⟩)
  have ht' : L.target i = j := by simp [target,hb,ht]
  have h₀ := h.rich_in hz ht'
  rw [primary,ite_eq_right hb]
  by_cases he : L.extra i = true
  · have hu : L.size i = L.s i + 1 := by simp [size,he]
    rw [hu] at hx hy ⊢
    have h₁ := h₀.stock hh (hx.down (by omega)) (hy.down (by omega))
    have h₂ := one_stock (h.atom_in hz he)
    have h₃ := h₁.join h₂ (by rintro _ _ ⟨⟨h',_⟩,_⟩ ⟨rfl,rfl⟩;exact avoid_last hx h')
    rw [show L.s i+1+(L.s i-1)^2 = L.s i+(L.s i-1)^2+1 by omega]
    apply h₃.relax
    intro a b hp
    refine ⟨?_,fun he' => False.elim (by simp [he] at he')⟩
    rw [hu]
    rcases hp with ⟨⟨h₄,h₅⟩,_⟩|⟨rfl,rfl⟩
    · exact ⟨h₄.grow,h₅.grow⟩
    exact ⟨band.last,band.last⟩
  have hu : L.size i = L.s i := by simp [size,he]
  rw [hu] at hx hy ⊢
  refine (h₀.stock hh hx hy).relax ?_
  rintro a b ⟨hp,hq⟩
  rw [port,hu]
  exact ⟨hp,fun _ _ hh' ha hb' => by have := hq ha hb';omega⟩

theorem Seen.other (hz : z i = sample x y (L.s i)) (hh : 0 < L.s i)
    (hn : L.bypass i = true → L.extra i = false) (ht : L.side i = j) (hm : L.marked i)
    (hx : Distinct x (L.size i)) (hy : Distinct y (L.size i)) :
    Stock W (L.size i + L.second i) (rect x y (L.size i) (L.size i)) := by
  by_cases hb : L.bypass i = true
  · have hu : L.size i = L.s i := by simp [size,hn hb]
    rw [hu] at hx hy ⊢
    rw [second,ite_eq_left hb]
    exact ((h.rich_in hz (by simp [target,hb,ht])).stock hh hx hy).relax (fun _ _ p => p.1)
  have he : L.extra i = true := hm.resolve_right hb
  have hu : L.size i = L.s i + 1 := by simp [size,he]
  rw [hu] at hx hy ⊢
  rw [second,ite_eq_right hb]
  apply arms hx hy (h.diag_in hz)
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
