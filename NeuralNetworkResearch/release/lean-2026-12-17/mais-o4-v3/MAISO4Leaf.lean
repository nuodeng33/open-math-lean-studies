import MAISO4Score
/-! # Closing a leaf -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack

def test (a b c t : V) : Bool :=
  ((a.add b).add c).ok t &&
  (a.add b).ok t &&
  (a.add c).ok t &&
  (b.add c).ok t &&
  (a).ok t &&
  (b).ok t &&
  (c).ok t &&
  check a.tag b.tag c.tag
    (((a.add b).add c).sub t).tag
    ((a.add b).sub t).tag
    ((a.add c).sub t).tag
    ((b.add c).sub t).tag
    ((a).sub t).tag
    ((b).sub t).tag
    ((c).sub t).tag

set_option maxHeartbeats 1400000 in
theorem leaf {a b c t : V} (h : test a b c t) : Cone.Positive ⟨a,b,c,t⟩ := by
  intro i j k l hi hj hk hl
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hcheck⟩ := h
  have hres := check_sound hi hj hk hl (V.repr a) (V.repr b) (V.repr c)
    (V.relu ha hi hj hk hl)
    (V.relu hb hi hj hk hl)
    (V.relu hc hi hj hk hl)
    (V.relu hd hi hj hk hl)
    (V.relu he hi hj hk hl)
    (V.relu hf hi hj hk hl)
    (V.relu hg hi hj hk hl) hcheck
  simp only [V.eval_add] at hres
  have hh := split_score hres
  dsimp only at hh ⊢
  let A := a.eval i j k l
  let B := b.eval i j k l
  let C := c.eval i j k l
  let T := t.eval i j k l
  have ht : relu (-T) = 0 := max_eq_left (neg_nonpos.mpr (V.nn t hi hj hk hl))
  have hH : H A B C (-T) =
      relu (A+B+C-T)^5 + relu (A-T)^5 + relu (B-T)^5 + relu (C-T)^5 -
      (relu (A+B-T)^5 + relu (A+C-T)^5 + relu (B+C-T)^5) := by
    unfold H delta
    rw [ht]
    ring_nf
  have hM : M A B C (-T) =
      5*A*(relu (A+B+C-T)^4 + relu (A-T)^4) +
      (relu (A+B-T)^5 + relu (A+C-T)^5 + relu (B+C-T)^5) -
      (5*A*(relu (A+B-T)^4 + relu (A+C-T)^4) +
      (relu (A+B+C-T)^5 + relu (A-T)^5 + relu (B-T)^5 + relu (C-T)^5)) := by
    unfold M
    rw [hH]
    unfold delta
    ring_nf
  change 0 ≤ F A B C T
  unfold F
  dsimp only
  rw [hM,hH]
  exact hh

#print axioms leaf
end Pack

end
end MAIS.O4.Dense
