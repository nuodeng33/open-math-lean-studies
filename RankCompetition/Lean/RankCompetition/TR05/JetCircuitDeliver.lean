module

public import RankCompetition.TR05.JetCircuitMotions

/-!
All internal adjacent differences and both arms of the extra point occur in the limiting column space.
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
variable {L : Layout I} {z : I → Seed A B} {W : ℝ → Bands I A B} (h : L.Sent z W)
include h

theorem Sent.displace (i : I) (k l : ℕ) (hk : k+1 < L.s i) (hl : l+1 < L.s i) :
    Pi.single (L.target i) (shift (z i) k l) ∈ special W := by
  have he := change_two (fun t => h.main_left i t (dx (z i) (k+1)) _ hl)
    (fun t => h.main_right i t (dy (z i) (l+1)) _ hk)
  simp only [lag,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at he
  have eq : ∀ f g : Grid A B, (Pi.single (L.target i) (f-g) : I → Grid A B) =
      Pi.single (L.target i) f - Pi.single (L.target i) g :=
    fun _ _ => map_sub (LinearMap.single ℝ (fun _ : I => Grid A B) (L.target i)) _ _
  rw [shift,eq]
  exact he

theorem Sent.visible (j : I) :
    L.Seen z j ((special W).comap (LinearMap.single ℝ (fun _ : I => Grid A B) j)) := by
  constructor
  · exact fun i k hk => constant_in W (fun t _ => (h.send t i).dir j k hk)
  · intro i hi
    rw [← atom_eq]
    exact constant_in W (fun t _ => (h.single t i hi).dir j 0 Nat.zero_lt_one)
  · exact fun k hk v => steady 2 (by decide) (fun t => h.main_right j t v k hk)
  · exact fun k hk u => steady 2 (by decide) (fun t => h.main_left j t u k hk)
  · intro hj v
    exact steady 1 one_ne_zero (fun t => by rw [pow_one];exact h.small_right j t hj v)
  · intro hj u
    exact steady 1 one_ne_zero (fun t => by rw [pow_one];exact h.small_left j t hj u)
  · rintro i rfl k l hk hl
    exact h.displace i k l hk hl
  · rintro i he rfl k hk
    exact change_one (fun t => h.small_left i t he (dx (z i) k))
      (fun t => h.main_right i t (z i).2.2 k hk)
  rintro i he rfl k hk
  exact change_one (fun t => h.small_right i t he (dy (z i) k))
    (fun t => h.main_left i t (z i).2.1 k hk)

variable [Fintype I] [Fintype A] [Fintype B]

theorem Sent.sum_le : ∑ j, finrank ℝ (L.least z j) ≤ finrank ℝ (special W) := by
  exact separate_rows (fun j => L.least z j) _ (fun j _ hx => hx _ (h.visible j))

end Layout

end Circuit

end RankCompetition.TR05.Jet
