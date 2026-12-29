module

public import RankCompetition.TR05.JetTerminalFlexFiveBoard

/-!
Positive span conditions reduce to six coefficient comparisons. Both sides
have the same cubic part, so only a quadratic difference remains.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

namespace Poly

structure Form where
  c : ℕ
  x : ℕ
  y : ℕ

def delta (g a b : ℕ) := a + g*(a+b)

def highPart (g a b : ℕ) := delta g a b * (delta g a b + (a+b))

def val (F : Form) (g p a b : ℕ) := F.c + a*F.x + b*F.y + p*highPart g a b

def xx (g : ℕ) := (g+1)*(g+2)
def xy (g : ℕ) := (g+1)*(g+1)+g*(g+2)
def yy (g : ℕ) := g*(g+1)

theorem expand (F : Form) (g D d p e a b : ℕ) :
    (D+d*(a+b))*val F g p a b + e =
      (D*F.c+e) + a*(D*F.x+d*F.c) + b*(D*F.y+d*F.c) +
      a^2*(D*p*xx g+d*F.x) + (a*b)*(D*p*xy g+d*(F.x+F.y)) +
      b^2*(D*p*yy g+d*F.y) + (d*p)*(a+b)*highPart g a b := by
  unfold val highPart delta xx xy yy
  ring

def Check (g D k e : ℕ) (F G : Form) : Prop :=
  D*F.c+e ≤ k*G.c ∧
  D*F.x+5*F.c ≤ k*G.x+G.c ∧
  D*F.y+5*F.c ≤ k*G.y+G.c ∧
  D*xx g+5*F.x ≤ k*5*xx g+G.x ∧
  D*xy g+5*(F.x+F.y) ≤ k*5*xy g+(G.x+G.y) ∧
  D*yy g+5*F.y ≤ k*5*yy g+G.y

instance (g D k e : ℕ) (F G : Form) : Decidable (Check g D k e F G) := by
  unfold Check
  infer_instance

theorem compare {D e : ℕ} {F G : Form} (h : Check g D k e F G) (a b : ℕ) :
    (D+5*(a+b))*val F g 1 a b + e ≤ (k+(a+b))*val G g 5 a b := by
  have he := expand G g k 1 5 0 a b
  simp only [one_mul,add_zero] at he
  rw [expand,he]
  simp only [mul_one]
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)) (Nat.mul_le_mul_left _ h₂))
    (Nat.mul_le_mul_left _ h₃)) (Nat.mul_le_mul_left _ h₄)) (Nat.mul_le_mul_left _ h₅)) le_rfl

def demand (g n k u m s : ℕ) : Form :=
  let t := u+(3-g)+k*(g+1)
  ⟨n*u+m+k*s, (g+1)*t+n+s, g*t+s⟩

def target (g B r : ℕ) : Form :=
  ⟨r*(B+3), 5*(B+3)*(g+1)+r*(g+2), 5*(B+3)*g+r*(g+1)⟩

theorem demand_eq (g n k u m s a b : ℕ) :
    val (demand g n k u m s) g 1 a b =
      (n+delta g a b)*(u+a)+(m+(3-g)*delta g a b) +
        (k+(a+b))*(s+(g+1)*delta g a b) := by
  dsimp only [val,demand,highPart,delta]
  ring

theorem target_eq (g B r a b : ℕ) :
    val (target g B r) g 5 a b =
      (r+5*delta g a b)*(B+delta g a b+(a+b)+3) := by
  dsimp only [val,target,highPart,delta]
  ring

end Poly

end Five

end RankCompetition.TR05.Jet.Terminal
