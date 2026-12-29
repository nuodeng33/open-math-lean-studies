module

public import RankCompetition.TR05.JetTwinWide
public import RankCompetition.TR05.JetTwinRoute
public import RankCompetition.TR05.JetTwinRange4
public import RankCompetition.TR05.JetTwinRange20
public import RankCompetition.TR05.JetTwinRange28
public import RankCompetition.TR05.JetTwinRange40
public import RankCompetition.TR05.JetTwinRange50
public import RankCompetition.TR05.JetTwinRange60
public import RankCompetition.TR05.JetTwinRange70
public import RankCompetition.TR05.JetTwinRange90
public import RankCompetition.TR05.JetTwinRange115
public import RankCompetition.TR05.JetTwinRange148
public import RankCompetition.TR05.JetTwinRange184
public import RankCompetition.TR05.JetTwinRange212
public import RankCompetition.TR05.JetTwinRange247
public import RankCompetition.TR05.JetTwinRange311
public import RankCompetition.TR05.JetTwinRange680
public import RankCompetition.TR05.JetTwinRange1040
public import RankCompetition.TR05.JetTwinRange1400
public import RankCompetition.TR05.JetTwinRange1760

/-!
All triples whose two largest factors are tied and whose remaining factor is strictly shorter.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

namespace Check

theorem covered : rangeOK 4 2048 :=
  join cover4 (
    join cover20 (
    join cover28 (
    join cover40 (
    join cover50 (
    join cover60 (
    join cover70 (
    join cover90 (
    join cover115 (
    join cover148 (
    join cover184 (
    join cover212 (
    join cover247 (
    join cover311 (
    join cover680 (
    join cover1040 (
    join cover1400 (cover1760)))))))))))))))))

theorem known (ha : 2 ≤ a) (hab : a < b) (hb : 4 ≤ b) : Either a b (top a b) := by
  by_cases h : 224 ≤ b ∧ 18 ≤ a
  · exact Or.inl (Or.inr (all_pairs h.2 hab.le h.1))
  by_cases ht : b < 2048
  · exact covered b hb ht a ha (by unfold limit;split <;> omega)
  have hx := Nat.mul_le_mul (by omega : a ≤ 17) (Nat.pow_le_pow_left (by omega : a-2 ≤ 15) 2)
  obtain ⟨L,hL,_⟩ := equal_tail ha (by omega : a+8 ≤ b) (by omega)
  exact Or.inl (Or.inl ⟨Fin a,inferInstance,L,Fintype.card_fin _,hL⟩)

end Check

end RankCompetition.TR05.Jet.Twin
