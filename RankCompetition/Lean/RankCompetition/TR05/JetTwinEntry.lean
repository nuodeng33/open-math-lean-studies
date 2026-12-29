module

public import RankCompetition.TR05.JetTwinRoll
public import RankCompetition.TR05.JetTwinTrim

/-!
Realize the initial rows selected by the numerical test in an arbitrary three-axis subformat.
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

theorem empty_marks (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S) (he : n B.x = n B.y)
    {L : Layout (Fin (n B.z))} (h : L.Valid (n B.y) (n B.y) t)
    (hx : ∀ i, L.extra i = false) : ExistsAt p S t (n B.z) := by
  have h₀ : L.Valid (n B.x) (n B.y) t := by rw [he];exact h
  apply enlarge (use_schedule p hn B he.le (Fintype.card_fin _) h₀)
  rw [Layout.label_count]
  simp [Layout.multiplicity,hx]

theorem four_basis (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S) (he : n B.x = n B.y)
    (ha : n B.z ≤ 4) (hb : 64 ≤ n B.y) :
    ExistsAt p S (Check.top (n B.z) (n B.y)) (n B.z) := by
  have h := hn B.z
  have hs := Nat.mul_le_mul ha (Nat.pow_le_pow_left (by omega : n B.z-2 ≤ 2) 2)
  obtain ⟨L,hL,hx⟩ := equal_tail h (by omega : n B.z+8 ≤ n B.y) (by omega)
  exact empty_marks p hn B he hL hx

namespace Test
theorem entry (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (he : n B.x = n B.y) (ha : n B.z ≤ n B.y) (hb : 5 ≤ n B.y)
    (h : base (n B.z) (n B.y) k t = true) : ExistsAt p S t k := by
  simp only [base,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne] at h
  rcases h with (⟨⟨⟨ht,hr⟩,hh⟩,rfl⟩|⟨rfl,hp⟩)|⟨⟨⟨h₁,h₂⟩,rfl⟩,rfl⟩
  · exact (at_top p hn B he ha hb hh).down ht hr
  · obtain ⟨L,hL,hx⟩ := Check.rows_plain hp
    exact empty_marks p hn B he hL hx
  exact trim_six B (he.trans h₂) h₂ h₁

theorem from_run (p : Full n) (hn : ∀ j, 2 ≤ n j) {l : List ℕ} (B : Three S)
    (he : n B.x = n B.y) (ha : n B.z ≤ n B.y) (hb : 5 ≤ n B.y)
    (hx : Axes n Sᶜ l) (h : run (n B.z) (n B.y) k l t = true) :
    ExistsAt p univ t (prod l*k) := by
  obtain ⟨hh,hf⟩ := ordinary_bound hn B he
  have hv := run_ok hn hh hf (fun _ => entry p hn B he ha hb) hx disjoint_compl_left h
  rwa [show Sᶜ ∪ S = univ by ext; simp] at hv
end Test

end Twin

end RankCompetition.TR05.Jet
