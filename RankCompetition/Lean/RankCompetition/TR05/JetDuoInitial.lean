module

public import RankCompetition.TR05.JetDuoBudget
public import RankCompetition.TR05.JetCircuitSeparation

/-!
Five active labels suffice for each receiver.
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
variable [Fintype I] {D : Data I} (H : D.Valid a b r) (ha : 2 ≤ a) (hab : a ≤ b)
abbrev active (i j k : I) : Finset (Key I) := {P j,Q j,P i,Q i,Q k}

def setup (D : Data I) (i j k : I) (ha : 0 < a) (hb : 0 < b) (u : Key I) : Seed (Fin a) (Fin b) :=
  if u=P j then sample (early ha 0) (early hb 0) (D.p j)
  else if u=Q j then sample (skip (early ha 0) (D.p j)) (skip (early hb 0) (D.p j)) (D.l j)
  else if u=P i then sample (early ha (D.size j)) (early hb (D.size j)) (D.p i)
  else if u=Q i then sample (skip (early ha (D.size j)) (D.p i))
    (skip (early hb (D.size j)) (D.p i)) (D.l i)
  else if u=Q k then sample (late ha) (late hb) (D.l k)
  else 0

omit [Fintype I] in
theorem setup_mem (D : Data I) (i j k : I) (ha : 0 < a) (hb : 0 < b)
    (hk : k ≠ j) (hi : i ≠ j) (hki : k ≠ i) :
    D.Chosen (D.setup i j k ha hb) j (early ha 0) (early hb 0) ∧
    D.Chosen (D.setup i j k ha hb) i (early ha (D.size j)) (early hb (D.size j)) ∧
    D.setup i j k ha hb (Q k) = sample (late ha) (late hb) (D.l k) ∧
    ∀ u ∉ active i j k, D.setup i j k ha hb u = 0 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · simp [setup]
  · simp [setup,P,Q]
  · simp [setup,P,Q,hi]
  · simp [setup,P,Q,hi]
  · simp [setup,P,Q,hki,hk]
  intro u hu
  simp [active] at hu
  simp [setup,hu]

include H in
theorem count_active (i j k : I) (hk : k ≠ j) (hi : i ≠ j) (hki : k ≠ i) :
    D.size j + D.size i + D.l k + ∑ u ∈ (active i j k)ᶜ, D.len u = r := by
  have he := sum_add_sum_compl (active i j k) D.len
  rw [H.sum_len] at he
  have hq : (∑ u ∈ active i j k, D.len u) = D.size j + D.size i + D.l k := by
    simp [active,P,Q,hi.symm,hki.symm,hk.symm,len,size,add_assoc]
  rwa [hq] at he

end Data

end Duo

end RankCompetition.TR05.Jet
