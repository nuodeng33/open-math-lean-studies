module

public import RankCompetition.TR05.JetTerminalFlexSixPrice

/-!
Uniform enlargement preserves all row tests, including degree A−2 at the upper end.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Six

variable {A B C r n j w s m k u l x y a b g : ℕ}

open Five (Accept)

def Initial (A g B r l n j w s : ℕ) : Prop :=
  let k := B-j
  let u := n-1-w
  let m := r-n-s
  0 < n ∧ n < B ∧ j < B ∧ n+s ≤ r ∧ w+1 ≤ n ∧ k ≤ B-(n-u) ∧ u < k ∧
    (k+u ≤ n ∨ (g+2 < A ∧ k+u ≤ n+1 ∧ n ≤ m+1)) ∧
    ((l=0 ∧ Poly.Bound A g B r n k u m s) ∨
      (0 < l ∧ Four.fee n u+m ≤ k*(l-s) ∧ g*(max u 1+(A-2-g)) ≤ l-s))

instance (A g B r l n j w s : ℕ) : Decidable (Initial A g B r l n j w s) := by
  unfold Initial
  infer_instance

theorem enlarge (hg : 1 ≤ g) (hg' : g+2 ≤ A) (hr : r < A*B)
    (h : Initial A g B r l n j w s) (hf : l=0 ∨ Poly.Floor A g B r l)
    (ht : l=0 ∨ a=0) (hx : x = a+g*y) (hy : y = a+b)
    (hd : (r+A*x)*(B+x+y+C+(A-2)) ≤ A*(B+x+y)*C) (hc : B+x+y+A ≤ C) :
    Accept (B+x+y) C (r+A*x) (n+x) (j+x) (w+g*y) (s+(g+1)*x) := by
  unfold Initial at h
  obtain ⟨hn,hb,hj,hs,hw,hf',hu,hcut,hpay⟩ := h
  have h₁ := Nat.mul_le_mul_right y hg
  rw [one_mul] at h₁
  have h₃ : (g+1)*x+x+(A-2-g)*x=A*x := by
    nlinarith only [congrArg (·*x) (show g+(A-2-g)+2=A by omega)]
  have he : B+x+y-(j+x)=B-j+y := by omega
  have hrm : n+x-1-(w+g*y)=n-1-w+a := by omega
  have hm : r+A*x-(n+x)-(s+(g+1)*x)=r-n-s+(A-2-g)*x := by omega
  unfold Accept
  dsimp only
  rw [he,hrm,hm]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · rcases hcut with hcut|⟨h₀,hcut⟩
    · omega
    have h₂ := Nat.mul_le_mul_right x (by omega : 1 ≤ A-2-g)
    rw [one_mul] at h₂
    omega
  rcases hpay with ⟨_,hp⟩|⟨hl,hp,hg₀⟩
  · exact Poly.pay hn hr hp hx hy hd
  · have ha := ht.resolve_left hl.ne'
    have hxy : x=g*y := by omega
    rw [ha,add_zero]
    exact Poly.flat hp hg₀ (Poly.room hr (hf.resolve_left hl.ne') hxy hd hc) hxy

namespace Board

variable (P : Board A)

def Starts (g B r l : ℕ) : Prop :=
  1 ≤ g ∧ g+2 ≤ A ∧ A < r ∧ r < A*B ∧ P.Wired ∧ (∑ i, P.n i)=r ∧
  (l=0 ∨ Poly.Floor A g B r l) ∧
  ∀ i, (P.F i).card=g ∧ (P.incoming i).card=g ∧
    Initial A g B r l (P.n i) (P.n (P.f i)) (P.cost B i) (P.used i)

instance (g B r l : ℕ) : Decidable (P.Starts g B r l) := by
  unfold Starts
  infer_instance

theorem run (h : P.Starts g B r l)
    (ht : l=0 ∨ a=0) (hx : x = a+g*y) (hy : y = a+b)
    (hd : (r+A*x)*(B+x+y+C+(A-2)) ≤ A*(B+x+y)*C) (hc : B+x+y+A ≤ C) :
    ∃ D : Net (Fin A), D.Flexible (B+x+y) C (r+A*x) := by
  obtain ⟨hg,hg',hr,hr',hw,hcount,hf,hs⟩ := h
  have hb (i) : P.n i < B := (hs i).2.2.2.1
  apply (P.grow x).realize
  refine ⟨hw,by rw [grow_count,hcount],by omega,?_⟩
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := hs i
  rw [grow_cost _ x y i h₁ hb,grow_used _ x i h₂]
  exact enlarge hg hg' hr' h₃ hf ht hx hy hd hc

end Board

end Six

end RankCompetition.TR05.Jet.Terminal
