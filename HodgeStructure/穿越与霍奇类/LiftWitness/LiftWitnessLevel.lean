import LiftWitnessPosition

namespace LiftWitness

abbrev Coeffs (H : ℕ → Type*) := (r : ℕ) → ℕ → H r

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

def level (l : ℕ) (x : Coeffs H) : Prop :=
  ∀ r w, ¬Present l r w → x r w = 0

def cut (l : ℕ) (x : Coeffs H) : Coeffs H :=
  fun r w => if Present l r w then x r w else 0

theorem proper (l : ℕ) (x : Coeffs H) : level l (cut l x) := by
  intro r w h
  simp [cut,h]

theorem keep {l : ℕ} {x : Coeffs H} (hx : level l x) : cut l x = x := by
  funext r w
  by_cases h : Present l r w
  · simp [cut,h]
  · simp [cut,h,hx r w h]

theorem clip {l h m : ℕ} (hl : l ≤ h) (hm : h ≤ m)
    {x : Coeffs H} (hx : level m x) : cut l (cut h x) = cut l x := by
  funext r w
  by_cases a : Present l r w
  · by_cases b : Present m r w
    · simp [cut,a,between hl hm a b]
    · simp [cut,hx r w b]
  · simp [cut,a]

theorem clip_add (l : ℕ) (x y : Coeffs H) :
    cut l (x+y) = cut l x + cut l y := by
  funext r w
  by_cases a : Present l r w <;> simp [cut,a]

end LiftWitness
