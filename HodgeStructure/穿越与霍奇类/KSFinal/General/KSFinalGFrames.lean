import KSFinalGChartNorm

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {I A : Type} [CommRing A] [Algebra ℚ A]

namespace Chart
variable (t : Chart m A) (s : Shape m r) (D : Domain I A)


def normal (h : ℚ) (u v : A) := ∀ i,
    D.val i u * D.val i (t.leftDen s h) = 1 ∧
    D.val i v * D.val i (t.rightDen s h) = 1

theorem eventually_normal [Finite I] :
    ∀ᶠ h in 𝓝 (0:ℚ), ∃ u v, t.normal s D h u v := by
  have hn : ∀ᶠ h in 𝓝 (0:ℚ), ∀ i,
      D.val i (t.leftDen s h)≠0 ∧ D.val i (t.rightDen s h)≠0 := by
    rw [Filter.eventually_all]
    intro i
    simp only [left_den,right_den]
    have ha : Continuous fun h : ℚ => 1 - (h:ℝ)^2 * D.val i (t.S s) := by fun_prop
    have hb : Continuous fun h : ℚ => 1 - (h:ℝ)^4 * D.val i (t.T s) := by fun_prop
    exact (ha.continuousAt.eventually_ne (by simp)).and (hb.continuousAt.eventually_ne (by simp))
  filter_upwards [hn] with h hh
  obtain ⟨u,hu⟩ := D.invert (t.leftDen s h) (fun i => (hh i).1)
  obtain ⟨v,hv⟩ := D.invert (t.rightDen s h) (fun i => (hh i).2)
  refine ⟨u,v,fun i => ?_⟩
  rw [hu,hv,inv_mul_cancel₀ (hh i).1,inv_mul_cancel₀ (hh i).2]
  exact ⟨rfl,rfl⟩

def frames (h : ℚ) (u v : A) (hn : t.normal s D h u v) : Frames s D where
  x j := u * t.left s h j
  y j := v * t.right s h j
  valid i := by
    simp only [map_mul]
    change s.legal ((D.val i u) • (t.rawX s D h i)) ((D.val i v) • (t.rawY s D h i))
    rw [Shape.legal,Shape.dot_scaled,Shape.dot_scaled,Shape.dot_scaled,raw_normX,raw_normY,
        raw_perp,mul_zero,← pow_two,← pow_two,← mul_pow,← mul_pow,(hn i).1,(hn i).2]
    simp

theorem normalized_turn (h : ℚ) (u v : A) (hn : t.normal s D h u v) (i : I) :
    s.turn ((t.frames s D h u v hn).X i) ((t.frames s D h u v hn).Y i) =
    ((D.val i u)*(D.val i v)) • s.turn (t.rawX s D h i) (t.rawY s D h i) := by
  change s.turn (fun j => D.val i (u * t.left s h j)) (fun j => D.val i (v * t.right s h j)) = _
  simp only [map_mul]
  exact s.turn_scaled (t.rawX s D h i) (t.rawY s D h i) (D.val i u) (D.val i v)

theorem normal_nonzero {h : ℚ} {u v : A} (hn : t.normal s D h u v) (i : I) :
    D.val i u * D.val i v ≠ 0 := by
  obtain ⟨ha,hb⟩ := hn i
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one ha) (left_ne_zero_of_mul_eq_one hb)

end Chart

end Standard
end
end KSFinal
