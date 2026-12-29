module

public import RankCompetition.TR05.JetSingleFrame
public import RankCompetition.TR05.JetRows
public import RankCompetition.TR05.BandBounds

/-!
Iterate ordinary independence by assigning the points to coefficient rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block RankCompetition.TR05.Confluence
variable {d r k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {i : Fin d}

theorem ordinary_step (p : Full n) (hi : i ∉ S) (hn : 0 < n i)
    (hr : r ≤ n i * k) (ho : Ordinary (chart p S) k)
    (hc : r + k*(∑ j ∈ S, (n j-1)) ≤ ∏ j ∈ S, n j) :
    Ordinary (chart p (insert i S)) r := by
  obtain ⟨c,hm⟩ := Band.schedule hn hr
  have bound (a : Fin (n i)) : (fiber c a).card ≤ k := by
    rw [show fiber c a = Band.group c a by ext j; simp [fiber]]
    exact hm a
  rw [ones_iff _ (Equiv.refl (Fin r))]
  refine add_mode p hi c (fun _ => Nat.zero_lt_one) ?_ ?_
  · intro a
    let e : ↥(fiber c a) ≃ Fin (fiber c a).card := (fiber c a).equivFin
    exact (ones_iff _ e).mp (ho.down (bound a))
  intro a
  have hb : (fiber c a).card ≤ k := bound a
  have h := Nat.mul_le_mul_right (∑ j ∈ S, (n j-1)) hb
  have hh := card_le_univ (fiber c a)
  rw [Fintype.card_fin] at hh
  simp only [demand,sum_const,smul_eq_mul,mul_one,card_compl,Fintype.card_fin]
  omega

end RankCompetition.TR05.Jet
