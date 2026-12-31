import ResidueSheets

namespace Sheets

structure Cube where
  x₀ : ℤ
  x₁ : ℤ
  x₂ : ℤ
  x₃ : ℤ
  y₀ : ℤ
  y₁ : ℤ
  y₂ : ℤ
  y₃ : ℤ
  z₀ : ℤ
  z₁ : ℤ
  z₂ : ℤ
  z₃ : ℤ

def cycle (w : Cube) : Prop :=
  (w.x₀ + w.y₀ + w.z₀)%2=0 ∧ (w.x₀ + w.y₁ + w.z₁)%2=0 ∧
  (w.x₁ + w.y₀ + w.z₂)%2=0 ∧ (w.x₂ + w.y₂ + w.z₀)%2=0 ∧
  (w.x₁ + w.y₁ + w.z₃)%2=0 ∧ (w.x₂ + w.y₃ + w.z₁)%2=0 ∧
  (w.x₃ + w.y₂ + w.z₂)%2=0 ∧ (w.x₃ + w.y₃ + w.z₃)%2=0

def faces (w : Cube) (a b c d : ℤ) : Prop :=
  w.x₀%2=0 ∧ (w.x₁-b)%2=0 ∧ (w.x₂-c)%2=0 ∧ (w.x₃-b-c)%2=0 ∧
  (w.y₀-d)%2=0 ∧ (w.y₁-a)%2=0 ∧ (w.y₂-c-d)%2=0 ∧ (w.y₃-c-a)%2=0 ∧
  (w.z₀-d)%2=0 ∧ (w.z₁-a)%2=0 ∧ (w.z₂-b-d)%2=0 ∧ (w.z₃-b-a)%2=0

theorem decompose {w : Cube} (h : cycle w) (hx : w.x₀%2=0) :
    faces w (w.y₁%2) (w.x₁%2) (w.x₂%2) (w.y₀%2) := by
  unfold cycle at h
  unfold faces
  omega

theorem outer {w : Cube} (h : cycle w) (hx : w.x₀%2=0) (hz : w.z₀%2=0) :
    ∃ a b c, faces w a b c 0 := by
  have he := decompose h hx
  have hy : w.y₀%2=0 := by
    unfold cycle at h
    omega
  rw [hy] at he
  exact ⟨_,_,_,he⟩

theorem obstruction {w : Cube} {a b c : ℤ} (h : faces w a b c 0) :
    w.y₀%2=0 ∧ w.z₀%2=0 := by
  unfold faces at h
  omega

theorem oneFace {w : Cube} (h : cycle w) (hx : w.x₀%2=0)
    (hy : ¬∃ a b c, faces w a b c 0) :
    w.y₀%2=1 ∧ w.z₀%2=1 ∧ ∃ a b c, faces w a b c 1 := by
  have h' : w.z₀%2 ≠ 0 := fun z => hy (outer h hx z)
  have he := decompose h hx
  have hw : w.y₀%2=1 := by
    unfold cycle at h
    omega
  rw [hw] at he
  exact ⟨hw,by omega,_,_,_,he⟩

theorem unitClasses : ∀ x y : Fin 2, ∀ z : Fin 2,
    let a := (2^x.val)*(3^y.val)*(5^z.val)
    (a % 2 = 0 ∨ a%8 ≠ 1 ∨ (x.val=0 ∧ y.val=0 ∧ z.val=0)) := by decide +kernel

theorem localChoices : ∀ a b : Bool,
    ((a = true ∨ b = true) ∧ (a=false ∨ b=false)) ↔ (a ≠ b) := by decide

theorem missing : (183:ℤ) = 3*61 ∧ (-183:ℤ)%8=1 ∧ (-61:ℤ)%3=2 ∧
    (-183:ℤ)%5=2 ∧ (-61:ℤ)%5=4 := by decide

end Sheets
