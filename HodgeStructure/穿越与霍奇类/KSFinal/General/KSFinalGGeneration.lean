import KSFinalGLayers

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

namespace Shape
variable (s : Shape m r)


theorem complete_star (R : Submodule ℚ (Mat m r ℚ)) (hr : closed R)
    (h : ∀ i, s.rot i b∈R) : s.rotations ≤ R := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,_,rfl⟩
  by_cases hi : i=b
  · subst i
    rw [s.rot_flip b j]
    exact R.neg_mem (h j)
  by_cases hj : j=b
  · subst j
    exact h i
  have ht := hr _ (h i) _ (h j)
  rw [s.same_end i b j hi hj,s.w_b,one_smul] at ht
  exact (R.neg_mem_iff).mp ht

def buddy (j : Fin r) : Fin m := j.castLE s.lo

theorem buddy_injective : Function.Injective s.buddy := Fin.castLE_injective s.lo

variable {R : ℚ → Submodule ℚ (Mat m r ℚ)}

theorem detect_pair (hr : ∀ t, closed (R t)) (hp : jet R s.P 0)
    (i : Fin m) (j : Fin r) (hx : jet R (s.X i) (s.Y j)) :
    s.rot (e j) b ∈ attainable R := by
  have h₁ := hx.bracket hp hr
  rw [show br (s.X i) 0 = 0 by rw [br,mul_zero,zero_mul,sub_self],zero_add] at h₁
  have h₂ := hx.bracket h₁ hr
  rw [s.xxp,s.xyp,s.yxp,← two_smul ℚ] at h₂
  have h₃ := h₂.add (hp.smul (-(s.p i)))
  rw [neg_smul,add_neg_cancel,smul_zero,add_zero] at h₃
  have hz := undo_scale _ _ _ (by norm_num : (2:ℚ)≠0) h₃.direction
  have h := attainable_closed R hr _ hx.position _ hz
  rw [s.xz,Submodule.neg_mem_iff] at h
  exact undo_scale _ _ _ (s.hp i).ne' h

/-- One-sided bounds on the actual generated spaces suffice. The
    zeroth-order and first-order information is used at the same h. -/
theorem layers (hr : ∀ t, closed (R t)) (hb : ∀ t, R t ≤ s.rotations)
    (hp : jet R s.P 0) (hx : ∀ i, s.X i ∈ attainable R)
    (hy : ∀ j, jet R (s.X (s.buddy j)) (s.Y j)) :
    ∀ᶠ t in 𝓝 (0:ℚ), t ≠ 0 → R t = s.rotations := by
  apply eventual_span _ R hb
  apply s.complete_star _ (attainable_closed R hr)
  intro i
  rcases cases_axis i with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact hp.position
  · rw [s.rot_self]
    exact (attainable R).zero_mem
  · exact hx j
  · exact s.detect_pair hr hp _ j (hy j)

end Shape

end Standard
end
end KSFinal
