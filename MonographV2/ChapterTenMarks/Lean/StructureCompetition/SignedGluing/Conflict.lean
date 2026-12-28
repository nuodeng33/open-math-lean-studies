module

public import StructureCompetition.SignedGluing.UnsignedPair

/-!
# The obstruction from opposite signs at two limiting roots

FIVE-JOINT.md §4. A square with positive denominator has positive
first invariant factor. Therefore opposite signs of the second factor
exclude all nearby pairs of positions.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {z : Panel} {t K r s a : ℝ}

theorem HasSquare.first_pos (h : HasSquare z t) (hd : 0 < denominator (arcRows z t)) :
    0 < (value z t).1 := by
  apply div_pos _ hd
  obtain ⟨q,hq⟩ := h
  rw [hq] at hd ⊢
  have hn : q.a ≠ 0 := by
    intro he
    simp [denominator,rowsVector,polar,he] at hd
  change 0 < q.a*q.a
  exact mul_self_pos.mpr hn

theorem RootControl.shrink (h : RootControl z a K r) (hs : 0 < s) (hl : s ≤ r) :
    RootControl z a K s :=
  ⟨h.one,hs,fun w hw t u ht hu => h.slope w (hw.trans_le hl) t u
    (ht.trans_le hl) (hu.trans_le hl),
    fun w hw t ht => h.den w (hw.trans_le hl) t (ht.trans_le hl),
    fun w hw y hy t u ht hu => h.lipschitz w (hw.trans_le hl) y (hy.trans_le hl) t u
      (ht.trans_le hl) (hu.trans_le hl)⟩

theorem SimpleAt.signed_near (h : SimpleAt z a) (hd : 0 < denominator (arcRows z a))
    (hσ : 0 < t*(value z a).2) :
    ∃ K r, RootControl z a K r ∧ ∀ w, dist w z < r → ∀ u, dist u a < r →
      HasSquare w u → 0 < t*invariant (value w u) := by
  obtain ⟨B,s,hc⟩ := h.control
  have hi : ContinuousAt (fun p : Panel × ℝ => t*(value p.1 p.2).2) (z,a) :=
    continuousAt_const.mul h.smooth.continuousAt.snd.snd
  have h₁ := continuous_denominator.continuousAt (x:=(z,a)) |>.eventually (lt_mem_nhds hd)
  have h₂ := hi.eventually (lt_mem_nhds hσ)
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  refine ⟨B,min r s,hc.shrink (lt_min hr hc.positive) (min_le_right ..),?_⟩
  intro w hv u hu hs
  obtain ⟨hp,hq⟩ := hw (show (w,u) ∈ Metric.ball (z,a) r from by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (lt_min_iff.mp hv).1 (lt_min_iff.mp hu).1)
  rw [invariant,mul_left_comm]
  exact mul_pos (hs.first_pos hp) hq

end
end StructureCompetition.SignedGluing
