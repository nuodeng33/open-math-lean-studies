import CubicNorm

namespace CubicBlocks

variable {t a b c k : ℤ}

theorem gapFour (a b : ℤ) : ∀ s : ℤ, a*a+a*b+b*b ≠ 4*s+2 := by
  intro s h
  let x := a / 2
  let y := b / 2
  have ha : a = 2*x ∨ a = 2*x+1 := by unfold x; omega
  have hb : b = 2*y ∨ b = 2*y+1 := by unfold y; omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] at h <;>
    ring_nf at h <;> omega

theorem skipped (h : Admits t a b c k) : side k = 0 ∨ 3 ≤ side k := by
  obtain ⟨hp,hq,_⟩ := sideFacts k
  have e := h.quad.trans hq.symm
  by_contra! bad
  have r : side k = 1 ∨ side k = 2 := by omega
  rcases r with r|r
  · apply gapFour a b 0
    rw [e,r]
    decide
  · apply gapFour a b 1
    rw [e,r]
    decide

theorem upper (h : Admits t a b c k) :
    side k ≤ t ∧ side k*(side k+1) ≤ 3*(t-side k)^2 := by
  have p := h.ca
  have q := h.cb
  have r := h.cc
  have s := h.sum
  refine ⟨by omega,?_⟩
  rw [(sideFacts k).2.1, ← h.quad]
  let u := t-side k
  have x : 0 ≤ u-a := by unfold u; omega
  have y : 0 ≤ u-b := by unfold u; omega
  have z : 0 ≤ u-c := by unfold u; omega
  change _ ≤ 3*u^2
  rw [show c = -a-b by omega] at z
  nlinarith [mul_nonneg x y, mul_nonneg x z, mul_nonneg y z]

theorem firstLarge (h : Admits t a b c k) (hne : side k ≠ 0) :
    3 ≤ side k ∧ side k + 2 ≤ t ∧ 17 ≤ 2+3*t := by
  have h3 := (skipped h).resolve_left hne
  obtain ⟨hs,hq⟩ := upper h
  have h2 : side k + 2 ≤ t := by
    by_contra! bad
    have eq : t-side k = 0 ∨ t-side k = 1 := by omega
    rcases eq with eq|eq <;> rw [eq] at hq <;> nlinarith
  exact ⟨h3,h2,by omega⟩

theorem ordinary (h : Admits t a b c k) (he : side k = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ (k=0 ∨ k= -1) := by
  have ez := h.quad.trans (sideFacts k).2.1.symm
  rw [he] at ez
  have hc := h.sum
  have ha : a=0 := by nlinarith [sq_nonneg (a+2*b)]
  have hb : b=0 := by nlinarith [sq_nonneg (b+2*a)]
  unfold side at he
  exact ⟨ha,hb,by omega,by omega⟩

end CubicBlocks
