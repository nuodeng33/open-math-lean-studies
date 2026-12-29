module

public import RankCompetition.TR05.JetTwinLargeRise
public import RankCompetition.TR05.JetTwinBinary

/-!
Separate the square-volume bound, repeated extensions and the last short-axis cases.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Twin
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane

variable {a b u : ℕ}

theorem middle (hn : ∀ j, 2 ≤ n j) (hs : Disjoint T S)
    (he : (∑ j ∈ S, (n j-1)) = b+b+a-3) (hf : (∏ j ∈ S, n j) = b*b*a)
    (hT : (∑ j ∈ T, (n j-1)) = u) (hpos : 0 < T.card)
    (ha : 2 ≤ a) (hz : a ≤ 23) (hb : 64 ≤ b) (hm : ∀ i ∈ T, n i ≤ a)
    (hr : r*(b+b+a-2+u) ≤ (∏ j ∈ T, n j)*(b*b*a))
    (h : ExistsAt p S (b*b*a/(b+b+a-2)) (2*a))
    (h' : a ≤ 4 → ExistsAt p S (b*b*a/(b+b+a-2)) a) :
    Reaches p (T ∪ S) r ∨
      (b+b+a-2+u)^2*b ≤ (∏ j ∈ T, n j)*(b*b*a) ∨
        (r+((r-1)/b+1)*(b+a-2+u-1))*b ≤ (∏ j ∈ T, n j)*(b*b*a) := by
  by_cases hu : u ≤ b
  · by_cases hh : 5 ≤ T.card*a
    · exact Or.inl (repeat_wide hn hs he hf hT ha hz hb hu hr h hm hh)
    have hx : a ≤ 4 := by have := Nat.mul_le_mul_right a hpos; omega
    by_cases h₂ : 3 ≤ a
    · have ht : T.card = 1 := by have := Nat.mul_le_mul_left T.card h₂;omega
      obtain ⟨j,hj⟩ := card_eq_one.mp ht
      subst T
      rw [sum_singleton] at hT
      rw [prod_singleton,← hT] at hr
      rw [singleton_union]
      exact Or.inl (single hn (disjoint_singleton_left.mp hs) he hf h₂ hx hb
        (hm _ (mem_singleton_self _)) hr (h' hx))
    obtain rfl : a=2 := by omega
    have ha' : ∀ j ∈ T, n j = 2 := fun j hj => (hm j hj).antisymm (hn j)
    have hv : (∏ j ∈ T, n j) = 2^T.card := by
      rw [prod_congr (s₂:=T) (g:=fun _ => 2) rfl ha',prod_const]
    have hs' : u=T.card := by
      rw [← hT,sum_congr (s₂:=T) (g:=fun _ => 1) rfl (fun j hj => by rw [ha' j hj])]
      simp
    rw [hs',hv,Nat.add_sub_cancel] at hr
    right;right
    rw [hs',hv,Nat.add_sub_cancel]
    have hh' := Nat.mul_le_mul_right b (tiny hb hpos (by omega) hr)
    exact hh'.trans (by ring_nf;exact le_rfl)
  have hv := pair_estimate (q:=22) (T:=T) (g:=n)
    (fun j _ => hn j) (fun j hj => (hm j hj).trans hz)
  rw [hT] at hv
  exact Or.inr (Or.inl (giant ha hz hb (by omega) hv))

end Twin

end RankCompetition.TR05.Jet
