module

public import RankCompetition.TR05.JetTerminalFlexSixBoard
public import RankCompetition.TR05.JetTerminalFlexFivePrice

/-!
Six coefficient inequalities certify a two-variable family over any row count.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Six

variable {A B C r n j w s m k u l x y a b g : ℕ}

namespace Poly

open Five.Poly (Form delta val highPart xx xy yy expand)

def Check (A g D k e : ℕ) (F G : Form) : Prop :=
  D*F.c+e ≤ k*G.c ∧
  D*F.x+A*F.c ≤ k*G.x+G.c ∧
  D*F.y+A*F.c ≤ k*G.y+G.c ∧
  D*xx g+A*F.x ≤ k*A*xx g+G.x ∧
  D*xy g+A*(F.x+F.y) ≤ k*A*xy g+(G.x+G.y) ∧
  D*yy g+A*F.y ≤ k*A*yy g+G.y

instance (A g D k e : ℕ) (F G : Form) : Decidable (Check A g D k e F G) := by
  unfold Check
  infer_instance

theorem compare {D e : ℕ} {F G : Form} (h : Check A g D k e F G) (a b : ℕ) :
    (D+A*(a+b))*val F g 1 a b + e ≤ (k+(a+b))*val G g A a b := by
  have he := expand G g k 1 A 0 a b
  simp only [one_mul,add_zero] at he
  rw [expand,he]
  simp only [mul_one]
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)) (Nat.mul_le_mul_left _ h₂))
    (Nat.mul_le_mul_left _ h₃)) (Nat.mul_le_mul_left _ h₄)) (Nat.mul_le_mul_left _ h₅)) le_rfl

def demand (A g n k u m s : ℕ) : Form :=
  let t := u+(A-2-g)+k*(g+1)
  ⟨n*u+m+k*s, (g+1)*t+n+s, g*t+s⟩

def target (A g B r : ℕ) : Form :=
  ⟨r*(B+(A-2)), A*(B+(A-2))*(g+1)+r*(g+2), A*(B+(A-2))*g+r*(g+1)⟩

theorem demand_eq (A g n k u m s a b : ℕ) :
    val (demand A g n k u m s) g 1 a b =
      (n+delta g a b)*(u+a)+(m+(A-2-g)*delta g a b) +
        (k+(a+b))*(s+(g+1)*delta g a b) := by
  dsimp only [val,demand,highPart,delta]
  ring

theorem target_eq (A g B r a b : ℕ) :
    val (target A g B r) g A a b =
      (r+A*delta g a b)*(B+delta g a b+(a+b)+(A-2)) := by
  dsimp only [val,target,highPart,delta]
  ring

end Poly

end Six

end RankCompetition.TR05.Jet.Terminal
