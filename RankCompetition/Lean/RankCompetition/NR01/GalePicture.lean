module

public import RankCompetition.NR01.GaleMarks
public import RankCompetition.NR01.GaleBalance

/-!
One common perturbation works for every polygon label on both sides. The full rank-nine hypothesis gives the complementary dimensions, and the recorded marks represent the original slack rays exactly.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

variable {n : ℕ} [NeZero n]

structure Picture (p : Pair n 9) where
  lhs : Submodule ℝ E
  rhs : Submodule ℝ E
  u : E
  v : E
  b : E
  c : E
  anchor : Anchor lhs u b
  other : Anchor rhs v c
  gen : General lhs
  gen' : General rhs
  rank : finrank ℝ lhs = 6
  rank' : finrank ℝ rhs = 6
  perp : Perp lhs ≤ rhs
  cols : Marks p lhs rhs u v b c
  rows : Marks p.flip rhs lhs v u c b

theorem combined (p : Pair n 9) (hn : 3 ≤ n)
    (hV : finrank ℝ p.dir = 5) (hW : finrank ℝ p.flip.dir = 5) :
    Nonempty (Picture p) := by
  have hv : finrank ℝ p.space = 6 := by rw [← p.mass_dim hn,hV]
  have hw : finrank ℝ p.flip.space = 6 := by rw [← p.flip.mass_dim hn,hW]
  have hf := complementary p hn hV hW
  have he := complementary p.flip hn hW hV
  obtain ⟨P⟩ := perturb hv hw hf
  obtain ⟨m,hU,hB,h₁,h₂⟩ :=
    ((eventually_pos (F:=P.A) (P.tendA p.base) p.base_pos).and
      ((eventually_pos (F:=P.B) (P.tendB p.flip.base) p.flip.base_pos).and
        ((eventual_marks (B:=P.B) p hn hf P.tendA).and
          (eventual_marks (B:=P.A) p.flip hn he P.tendB)))).exists
  have hd : Dual (P.A m) (P.B m) := P.pair m
  have ha := anchor_scale ((map_iff (P.A m) _ _).mpr p.base_mem) hU hB
  have ha' := anchor_scale ((map_iff (P.B m) _ _).mpr p.flip.base_mem) hB hU
  exact ⟨⟨_,_,_,_,_,_,ha,ha',P.left m,P.right m,
    (mapped_dim _ _).trans hv,(mapped_dim _ _).trans hw,P.flag m,
    h₁ hd (P.left m) _ _ _ ha ha',h₂ hd.symm (P.right m) _ _ _ ha' ha⟩⟩

theorem simultaneous (p : Pair n 9) (hn : 25 ≤ n) : Nonempty (Picture p) := by
  obtain ⟨hv,hw⟩ := balanced p hn
  exact combined p (by omega) hv hw

theorem model (hn : 25 ≤ n) (h : Factors (slack n) 9) :
    ∃ p : Pair n 9, Nonempty (Picture p) := by
  obtain ⟨p⟩ := Pair.of_factors (by omega) h
  exact ⟨p,simultaneous p hn⟩

end RankCompetition.NR01.Gale.Flag
