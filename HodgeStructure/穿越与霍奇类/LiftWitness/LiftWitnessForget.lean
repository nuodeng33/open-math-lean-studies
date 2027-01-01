import LiftWitnessSurvive

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

def settled (H : ℕ → Type*) [∀ i, AddCommGroup (H i)] (l m : ℕ) : Prop :=
  ∀ x : Coeffs H, (∃ y, level m y ∧ cut l y = x) ↔
    (∃ z, Compatible z ∧ z l = x)

theorem settled_iff {l m : ℕ} (h : l ≤ m) :
    settled H l m ↔ ∀ r : ℕ, 0 < r → r*(m-l)+2 ≤ l → ∀ v : H r, v = 0 := by
  constructor
  · intro ha r hr hd v
    obtain ⟨y,w,hy,hw⟩ := keep_slot h hd v
    have hfl := ((limit_image _ _).mp ((ha _).mp ⟨y,hy,rfl⟩)).2
    exact hw.symm.trans (hfl r hr w)
  · intro ha x
    rw [limit_image]
    refine ⟨?_,fun ⟨hx,hs⟩ => ⟨x,further h hx hs,keep hx⟩⟩
    rintro ⟨y,hy,rfl⟩
    refine ⟨proper _ _,?_⟩
    intro r hr w
    by_cases a : Present l r w
    · by_cases b : Present m r w
      · exact ha r hr ((room h).mp ⟨w,a,b⟩) _
      · simp [cut,hy r w b]
    · simp [cut,a]

theorem first_nonzero {l m s : ℕ} (h : l ≤ m) (hs : 0 < s)
    (earlier : ∀ r : ℕ, 0 < r → r < s → ∀ v : H r, v = 0) {v : H s} (hv : v ≠ 0) :
    settled H l m ↔ l < s*(m-l)+2 := by
  rw [settled_iff h]
  constructor
  · intro h0
    exact Nat.lt_of_not_ge fun h1 => hv (h0 s hs h1 v)
  · intro h0 r hr h1
    apply earlier r hr
    by_contra! h2
    have := Nat.mul_le_mul_right (m-l) h2
    omega

end LiftWitness
