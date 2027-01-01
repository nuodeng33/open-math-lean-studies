import LiftWitnessLevel

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

def Flat (x : Coeffs H) : Prop := ∀ r, 0 < r → ∀ w, x r w = 0

theorem silent {l m : ℕ} (h : 2*l ≤ m+1)
    (x : Coeffs H) (hx : level m x) : Flat (cut l x) := by
  intro r hr w
  by_cases hl : Present l r w
  · have hf : ¬ Present m r w := by
      intro hm
      exact hr.ne' (cutoff h hl hm)
    simpa only [cut,ite_eq_left hl] using hx r w hf
  · simp [cut,hl]

theorem further {l m : ℕ} (hl : l ≤ m)
    {x : Coeffs H} (hx : level l x) (hs : Flat x) : level m x := by
  intro r w ha
  cases r with
  | zero =>
    apply hx
    simp only [at_zero] at ha ⊢
    omega
  | succ r => exact hs (r+1) (Nat.zero_lt_succ _) w

theorem exact_image {l m : ℕ} (hl : l ≤ m) (h : 2*l ≤ m+1) (x : Coeffs H) :
    (∃ y, level m y ∧ cut l y = x) ↔ level l x ∧ Flat x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨proper _ _,silent h y hy⟩
  · rintro ⟨hx,hs⟩
    exact ⟨x,further hl hx hs,keep hx⟩

end LiftWitness
