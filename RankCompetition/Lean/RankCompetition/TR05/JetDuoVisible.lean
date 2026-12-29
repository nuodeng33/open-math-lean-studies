module

public import RankCompetition.TR05.JetDuoDisplace
public import RankCompetition.TR05.JetCircuitDeliver

/-!
Simultaneous limiting columns in all three factors, using a common perturbation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

namespace Data
variable {D : Data I} {z : Key I → Seed A B} {W : ℝ → Bands I A B}
def Carried (D : Data I) (z : Key I → Seed A B) (W : ℝ → Bands I A B) : Prop :=
  ∀ t i, Offers (W t) (D.len i) (D.route t i) (z i)
variable (h : D.Carried z W)
include h

theorem Carried.left (i : Key I) (k : ℕ) (hk : k < D.len i) (u : A → ℝ) (t : ℝ) :
    D.patch i t (outer u (dy (z i) k)) (Layout.lag (fun l => outer u (dy (z i) l)) k) ∈ W t := by
  rw [← sent_x]
  exact (h t i).left _ _ hk

theorem Carried.right (i : Key I) (k : ℕ) (hk : k < D.len i) (v : B → ℝ) (t : ℝ) :
    D.patch i t (outer (dx (z i) k) v) (Layout.lag (fun l => outer (dx (z i) l) v) k) ∈ W t := by
  rw [← sent_y]
  exact (h t i).right _ _ hk

theorem Carried.visible (j : I) :
    D.View z j ((special W).comap (LinearMap.single ℝ (fun _ : I => Grid A B) j)) := by
  constructor
  · exact fun i k hk => constant_in W (fun t _ => (h t i).dir j k hk)
  · rintro i rfl k hk v
    exact constant (h.right i k hk v)
  · rintro i rfl k hk u
    exact constant (h.left i k hk u)
  · rintro i rfl k l hk hl
    have he := within (h.left i (l+1) hl (dx (z i) (k+1))) (h.right i (k+1) hk (dy (z i) (l+1)))
    simp only [Layout.lag,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at he
    exact he
  · rintro i rfl k hk l hl
    exact between (h.right (P i) k hk (dy (z (Q i)) l)) (h.left (Q i) l hl (dx (z (P i)) k))
  rintro i rfl k hk l hl
  exact between (h.left (P i) l hl (dx (z (Q i)) k)) (h.right (Q i) k hk (dy (z (P i)) l))

theorem Carried.sum_le [Fintype I] [Fintype A] [Fintype B] :
    ∑ j, finrank ℝ (D.least z j) ≤ finrank ℝ (special W) :=
  separate_rows (fun j => D.least z j) _ (fun j _ hx => hx _ (h.visible j))

end Data

end Duo

end RankCompetition.TR05.Jet
