import KSFinalGOpen

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {N : Type*}

def jet (R : ℚ → Submodule ℚ (Matrix N N ℚ)) (x y : (Matrix N N ℚ)) : Prop :=
  ∃ f : ℚ → (Matrix N N ℚ), Continuous f ∧ ∀ t : ℚ, t ≠ 0 →
    x + t • y + t^2 • f t ∈ R t

variable {R : ℚ → Submodule ℚ (Matrix N N ℚ)} {x y u v : (Matrix N N ℚ)}

theorem jet.position (h : jet R x y) : x ∈ attainable R := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨fun t => x+t • y+t^2 • f t,
    (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_id.pow 2).smul hf),by simp,h⟩

theorem jet.direction (h : jet R 0 y) : y ∈ attainable R := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨fun t => y + t • f t,continuous_const.add (continuous_id.smul hf),by simp,?_⟩
  intro t ht
  have he := h t ht
  rw [zero_add,pow_two,← smul_smul,← smul_add] at he
  exact undo_scale _ _ _ ht he

theorem jet.add (h : jet R x y) (k : jet R u v) : jet R (x+u) (y+v) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,k⟩ := k
  refine ⟨fun t => f t+g t,hf.add hg,?_⟩
  intro t ht
  convert (R t).add_mem (h t ht) (k t ht) using 1
  simp only [smul_add]
  abel

theorem jet.smul (h : jet R x y) (a : ℚ) : jet R (a • x) (a • y) := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨fun t => a • f t,by fun_prop,?_⟩
  intro t ht
  convert (R t).smul_mem a (h t ht) using 1
  module

theorem jet.bracket [Fintype N] [DecidableEq N] (h : jet R x y) (k : jet R u v) (hr : ∀ t, closed (R t)) :
    jet R (br x u) (br x v + br y u) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,k⟩ := k
  let r t := br (f t) u + br x (g t) + br (y+t • f t) (v+t • g t)
  refine ⟨r,?_,?_⟩
  · unfold r br
    fun_prop
  intro t ht
  convert hr t _ (h t ht) _ (k t ht) using 1
  simp only [r,br,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  module

theorem jet.isolate {c : ℚ} (h : jet R x y) (k : jet R (c • x) 0) (hc : (c:ℚ) ≠ 0) :
    y ∈ attainable R := by
  have hh := h.add (k.smul (-c⁻¹))
  rw [neg_smul,inv_smul_smul₀ hc,add_neg_cancel,smul_zero,add_zero] at hh
  exact hh.direction


end Standard
end
end KSFinal
