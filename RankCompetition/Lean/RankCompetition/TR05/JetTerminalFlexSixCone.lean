module

public import RankCompetition.TR05.JetTerminalFlexSixGrow

/-!
For arbitrary row count A the lattice of the two enlargement directions is
specified by the residue of r modulo A and two linear inequalities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Six

variable {A B C r n j w s m k u l x y a b g : ℕ}

variable {B₀ r₀ : ℕ}

def Above (A g B₀ r₀ l B r : ℕ) : Prop :=
  r%A = r₀%A ∧
  (g+1)*r₀+A*g*B ≤ (g+1)*r+A*g*B₀ ∧
  (g+2)*r+A*(g+1)*B₀ ≤ (g+2)*r₀+A*(g+1)*B ∧
  (l=0 ∨ (g+1)*r₀+A*g*B = (g+1)*r+A*g*B₀)

theorem parameters (ha : 0 < A) (h : Above A g B₀ r₀ l B r) :
    ∃ a b x y : ℕ, (l=0 ∨ a=0) ∧ x=a+g*y ∧ y=a+b ∧ B=B₀+x+y ∧ r=r₀+A*x := by
  obtain ⟨hm,hl,hu,hf⟩ := h
  have hr : r₀ ≤ r := by
    nlinarith only [Nat.mul_le_mul_left (g+1) hl,Nat.mul_le_mul_left g hu]
  let x := r/A-r₀/A
  have he : r=r₀+A*x := by
    have := Nat.mod_add_div r A
    have := Nat.mod_add_div r₀ A
    unfold x
    rw [Nat.mul_sub]
    omega
  rw [he] at hl hu hf
  have hb : B₀+x ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<A*(g+1))
    nlinarith only [hu, Nat.zero_le (A*x)]
  let y := B-B₀-x
  have hj : B=B₀+x+y := by unfold y; omega
  rw [hj] at hl hu hf
  have h₁ : g*y ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ ha
    nlinarith only [hl]
  have h₂ : x ≤ g*y+y := by
    apply Nat.le_of_mul_le_mul_left _ ha
    nlinarith only [hu]
  refine ⟨x-g*y,y-(x-g*y),x,y,?_,by omega,by omega,hj,he⟩
  refine hf.imp_right fun h' => Nat.sub_eq_zero_of_le ?_
  apply Nat.le_of_mul_le_mul_left _ ha
  nlinarith only [h']

theorem apply_base {P : Board A} (h : P.Starts g B₀ r₀ l)
    (hc : B+A ≤ C) (hd : r*(B+C+(A-2)) ≤ A*B*C) (ha : Above A g B₀ r₀ l B r) :
    ∃ D : Net (Fin A), D.Flexible B C r := by
  have hA : 0 < A := by have := h.2.1; omega
  obtain ⟨a,b,x,y,ht,hx,hy,rfl,rfl⟩ := parameters hA ha
  exact P.run h ht hx hy hd hc

end Six

end RankCompetition.TR05.Jet.Terminal
