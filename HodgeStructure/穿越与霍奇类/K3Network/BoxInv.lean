import BoxCore

namespace KSBox

def Vanish (b : ℕ) (v : Word b → ℤ) : Prop :=
  ∀ g : Word b, g ≠ zero b → fixed b v g = 0

theorem lower (b : ℕ) (v : Word (b+1) → ℤ) (h : Vanish (b+1) v) :
    Vanish b (left b v) ∧ Vanish b (right b v) ∧
    fixed b (left b v) (zero b) = fixed b (right b v) (zero b) := by
  have h₁ (g : Word b) : 2 * (fixed b (left b v) g - fixed b (right b v) g) = 0 := by
    rw [← nextNeg]
    apply h
    intro e
    exact Bool.noConfusion (show true = false from congrArg (Prod.fst (α := Bool) (β := Word b)) e)
  have h₂ (g : Word b) (hg : g ≠ zero b) :
      fixed b (left b v) g + fixed b (right b v) g = 0 := by
    rw [← nextPos]
    apply h
    intro e
    exact hg (congrArg (Prod.snd (α := Bool) (β := Word b)) e)
  refine ⟨fun g hg => ?_, fun g hg => ?_, ?_⟩
  · have := h₁ g
    have := h₂ g hg
    omega
  · have := h₁ g
    have := h₂ g hg
    omega
  · have := h₁ (zero b)
    omega

theorem recover (b : ℕ) (v : Word b → ℤ) (h : Vanish b v) (p : Word b) :
    fixed b v (zero b) = 2^b * v p := by
  induction b with
  | zero =>
    cases p
    simp [fixed,cost,raw,total,sign]
  | succ b ih =>
    obtain ⟨hL,hR,e⟩ := lower b v h
    rw [zero,nextPos,pow_succ]
    obtain ⟨bit,p⟩ := p
    cases bit with
    | false =>
      rw [← e, ih _ hL p]
      unfold left
      ring
    | true =>
      rw [e, ih _ hR p]
      unfold right
      ring

theorem primitive (b : ℕ) (v : Word b → ℤ) (h : Vanish b v) (n : ℤ)
    (id : fixed b v (zero b) = 2^(b+1) * n) (p : Word b) :
    v p = 2 * n := by
  rw [recover b v h p,pow_succ,mul_assoc] at id
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)) id

end KSBox