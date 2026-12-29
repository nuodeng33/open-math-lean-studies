module

public import RankCompetition.TR05.JetTerminalFlexFivePrice

/-!
Add the same number of coefficients to each source and extend the two grid
axes according to the number of primary receivers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

def Initial (g B r l n j w s : ℕ) : Prop :=
  let k := B-j
  let u := n-1-w
  let m := r-n-s
  0 < n ∧ n < B ∧ j < B ∧ n+s ≤ r ∧ w+1 ≤ n ∧ k ≤ B-(n-u) ∧ u < k ∧
    (k+u ≤ n ∨ (k+u ≤ n+1 ∧ n ≤ m+1)) ∧
    ((l=0 ∧ Poly.Bound g B r n k u m s) ∨
      (0 < l ∧ Four.fee n u+m ≤ k*(l-s) ∧ g*(max u 1+(3-g)) ≤ l-s))

instance (g B r l n j w s : ℕ) : Decidable (Initial g B r l n j w s) := by
  unfold Initial
  infer_instance

theorem enlarge (hg : 1 ≤ g) (hg' : g ≤ 2) (hr : r < 5*B)
    (h : Initial g B r l n j w s) (hf : l=0 ∨ Poly.Floor g B r l)
    (ht : l=0 ∨ a=0) (hx : x = a+g*y) (hy : y = a+b)
    (hd : (r+5*x)*(B+x+y+C+3) ≤ 5*(B+x+y)*C) (hc : B+x+y+5 ≤ C) :
    Accept (B+x+y) C (r+5*x) (n+x) (j+x) (w+g*y) (s+(g+1)*x) := by
  unfold Initial at h
  obtain ⟨hn,hb,hj,hs,hw,hf',hu,hcut,hpay⟩ := h
  have h₁ := Nat.mul_le_mul_right y hg
  have h₂ := Nat.mul_le_mul_right x (by omega : 1 ≤ 3-g)
  rw [one_mul] at h₁ h₂
  have h₃ : (g+1)*x+x+(3-g)*x=5*x := by
    nlinarith only [congrArg (·*x) (show g+(3-g)=3 by omega)]
  have he : B+x+y-(j+x)=B-j+y := by omega
  have hrm : n+x-1-(w+g*y)=n-1-w+a := by omega
  have hm : r+5*x-(n+x)-(s+(g+1)*x)=r-n-s+(3-g)*x := by omega
  unfold Accept
  dsimp only
  rw [he,hrm,hm]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · omega
  rcases hpay with ⟨_,hp⟩|⟨hl,hp,hg₀⟩
  · exact Poly.pay hn hr hp hx hy hd
  · have ha := ht.resolve_left hl.ne'
    have hxy : x=g*y := by omega
    rw [ha,add_zero]
    exact Poly.flat hp hg₀ (Poly.room hr (hf.resolve_left hl.ne') hxy hd hc) hxy

namespace Board

variable (P : Board)

def Starts (g B r l : ℕ) : Prop :=
  1 ≤ g ∧ g ≤ 2 ∧ 5 < r ∧ r < 5*B ∧ P.Wired ∧ (∑ i, P.n i)=r ∧
  (l=0 ∨ Poly.Floor g B r l) ∧
  ∀ i, (P.F i).card=g ∧ (P.incoming i).card=g ∧
    Initial g B r l (P.n i) (P.n (P.f i)) (P.cost B i) (P.used i)

instance (g B r l : ℕ) : Decidable (P.Starts g B r l) := by
  unfold Starts
  infer_instance

theorem run (h : P.Starts g B r l)
    (ht : l=0 ∨ a=0) (hx : x = a+g*y) (hy : y = a+b)
    (hd : (r+5*x)*(B+x+y+C+3) ≤ 5*(B+x+y)*C) (hc : B+x+y+5 ≤ C) :
    ∃ D : Net (Fin 5), D.Flexible (B+x+y) C (r+5*x) := by
  obtain ⟨hg,hg',hr,hr',hw,hcount,hf,hs⟩ := h
  have hb (i) : P.n i < B := (hs i).2.2.2.1
  apply (P.grow x).realize
  refine ⟨hw,by rw [grow_count,hcount],by omega,?_⟩
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := hs i
  rw [grow_cost _ x y i h₁ hb,grow_used _ x i h₂]
  exact enlarge hg hg' hr' h₃ hf ht hx hy hd hc

end Board

end Five

end RankCompetition.TR05.Jet.Terminal
