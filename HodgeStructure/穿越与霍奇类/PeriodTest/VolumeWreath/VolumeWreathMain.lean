import VolumeWreathBound

/-! From original degree weights to the unique bottom word. -/
noncomputable section
namespace VolumeWreath.Palette

def read : (n : ℕ) → (p : Palette) → (p.A → ℕ) → (top n p).A → ℕ
  | 0, _, f => f
  | n+1, p, f => read n p.step (p.expand f)

theorem read_total (n : ℕ) (p : Palette) (f : p.A → ℕ) :
    (top n p).pay (read n p f) (top n p).volume = total n p f := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih p.step (p.expand f)

theorem graded (n : ℕ) (p : Palette) : read n p p.grade = (top n p).grade := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih p.step

theorem only_bottom (n : ℕ) (p : Palette) (w : (top n p).Word (top n p).r) :
    weight w ≤ total n p p.grade ↔ w = (top n p).volume := by
  rw [degree]
  exact ⟨volume_only w, fun h => h ▸ volume_weight.le⟩

theorem main {p : Palette} (n : ℕ) (c : p.RealForm) :
    ∃! w : (top n p).Word (top n p).r,
      weight w ≤ total n p p.grade ∧
      weight w % 2 = 0 ∧
      weight w ≤ width n p * (p.a+n) ∧
      (top n p).a % 2 = (p.a+n) % 2 ∧
      (top n p).pay (read n p (fun _ => 1)) w = width n p ∧
      (∀ x, p.grade x = p.a+n → (top n p).pay (read n p (atom x)) w = 1) ∧
      (∀ x, p.a+n < p.grade x → (top n p).pay (read n p (atom x)) w = 0) := by
  refine ⟨(top n p).volume, ?_, fun w hw => (only_bottom n p w).mp hw.1⟩
  refine ⟨(only_bottom n p _).mpr rfl, ?_, ?_, top_parity n c, ?_, ?_, ?_⟩
  · rw [volume_weight, ← degree, total_even n c]
  · rw [volume_weight]
    exact room n p
  · rw [read_total, slots]
  · intro x hx
    rw [read_total, once x hx]
  · intro x hx
    rw [read_total, strict x hx]

end VolumeWreath.Palette
