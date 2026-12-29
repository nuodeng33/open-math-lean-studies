module

public import RankCompetition.TR05.JetTerminalFlexFiveBases
public import RankCompetition.TR05.JetTerminalFlexFiveShort

/-!
The two directions of extension become linear bounds on (B,r). Their
integrality follows from the residue of r modulo five.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

variable {B₀ r₀ : ℕ}

def Above (g B₀ r₀ l B r : ℕ) : Prop :=
  r%5 = r₀%5 ∧
  (g+1)*r₀+5*g*B ≤ (g+1)*r+5*g*B₀ ∧
  (g+2)*r+5*(g+1)*B₀ ≤ (g+2)*r₀+5*(g+1)*B ∧
  (l=0 ∨ (g+1)*r₀+5*g*B = (g+1)*r+5*g*B₀)

theorem parameters (hg : 1 ≤ g) (hg' : g ≤ 2) (h : Above g B₀ r₀ l B r) :
    ∃ a b x y : ℕ, (l=0 ∨ a=0) ∧ x=a+g*y ∧ y=a+b ∧ B=B₀+x+y ∧ r=r₀+5*x := by
  let x := (r-r₀)/5
  let y := B-B₀-x
  let a := x-g*y
  let b := y-a
  refine ⟨a,b,x,y,?_⟩
  unfold Above at h
  dsimp only [b,a,y,x]
  rcases (show g=1 ∨ g=2 by omega) with rfl|rfl <;> omega

theorem apply_base {P : Board} (h : P.Starts g B₀ r₀ l)
    (hc : B+5 ≤ C) (hd : r*(B+C+3) ≤ 5*B*C) (ha : Above g B₀ r₀ l B r) :
    ∃ D : Net (Fin 5), D.Flexible B C r := by
  obtain ⟨a,b,x,y,ht,hx,hy,rfl,rfl⟩ := parameters h.1 h.2.1 ha
  exact P.run h ht hx hy hd hc

theorem lower (hb : 5 ≤ B) (hc : B+5 ≤ C) (hr : r=5*B*C/(B+C+3)) :
    5*B+2 ≤ 2*r ∨ (B=5 ∧ r=13) := by
  have hu : 5*B*C < (r+1)*(B+C+3) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < B+C+3)).mp (by omega)
  by_cases ht : 5*B+2 ≤ 2*r
  · exact .inl ht
  have hw : 2*(r+1) ≤ 5*B+3 := by omega
  have hs : (5*B-3)+3=5*B := by omega
  have h₁ : B < 6 := by
    nlinarith only [hu,Nat.mul_le_mul_right (B+C+3) hw,
      Nat.mul_le_mul_left (5*B-3) hc,congrArg (·*C) hs,congrArg (·*(B+5)) hs]
  have he : B=5 := by omega
  subst B
  right
  constructor
  · rfl
  have h₀ : 13 ≤ r := by
    rw [hr]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 5+C+3)).mpr
    omega
  omega

end Five

end RankCompetition.TR05.Jet.Terminal
