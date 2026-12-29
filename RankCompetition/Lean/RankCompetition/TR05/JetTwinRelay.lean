module

public import RankCompetition.TR05.JetTwinDigits

/-!
Check all rows, the total size, and both fixed-point-free translations before admitting an allocation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

namespace Check
open Duo
variable {w k : ℕ}

theorem sound_relay (h : relay a b n r w k = true) : Allocated a b n r := by
  simp only [relay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hk,hn⟩,hr⟩,ht⟩,hv⟩ := h
  have hone : 1<n := by omega
  have hkn : k<n := by omega
  let D : Data (Fin n) := ⟨fun i => head w i,fun i => tail w i,rotation n 1 hone,rotation n k hkn⟩
  have he (i : Fin n) :
      (0 < D.p i ∧ 0 < D.l i) ∧ D.size i + D.size (D.f i) ≤ a ∧
        ((D.l i + D.size (D.second i) ≤ a ∧ D.l i + D.size (D.link i) + D.size (D.second i) ≤ b) ∨
          D.size (D.second i)+D.p (D.link i)+D.l i+1 ≤ a) ∧
        r-D.size (D.second i) + D.first (D.link i) + D.last i ≤
          (a-D.size (D.second i))*(b-D.size (D.second i)) := by
    have hx := all hv i i.isLt
    simp only [localTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx
    exact ⟨hx.1.1.1,hx.1.1.2,hx.1.2,hx.2⟩
  refine ⟨Fin n,inferInstance,D,Fintype.card_fin _,fun i => (he i).1,(mass (size w) n).trans ht,
    by simpa using hr,rotate_ne hone Nat.zero_lt_one,rotate_ne hkn hk,fun i => ?_,
    fun i => (he i).2.1,fun i => (he i).2.2.1.imp_right (fun h => h.trans (Nat.le_add_right ..)),
    fun i => (he i).2.2.2⟩
  have hh := rotate_cases hkn i
  have hg := rotate_cases hone (rotation n k hkn i)
  intro eq
  change rotation n 1 hone (rotation n k hkn i) = i at eq
  rw [eq] at hg
  omega

end Check

end RankCompetition.TR05.Jet.Twin
