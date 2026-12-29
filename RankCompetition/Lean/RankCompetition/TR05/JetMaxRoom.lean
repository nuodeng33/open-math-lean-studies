module

public import RankCompetition.TR05.JetMaxBox

/-!
Iteration of the load estimate while adjoining modes in decreasing order.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.MaxAxis

variable {n h M r a b : ℕ}

theorem Buffer.shrink (u : Buffer n h M b) (hab : a ≤ b) :
    Buffer n h M a :=
  (Nat.mul_le_mul_left h (Nat.add_le_add_left (Nat.sub_le_sub_right hab 1) _)).trans u

theorem Buffer.lift (u : Buffer n h M b) (hh : 3 ≤ h) (hb : 2 ≤ b) :
    Buffer n ((b-1)+h) (b*M) b := by
  unfold Buffer at *
  refine le_trans ?_ ((Nat.mul_le_mul_left b u).trans (by rw [mul_left_comm]))
  obtain ⟨x,rfl⟩ : ∃ x,b=x+2 := ⟨b-2,by omega⟩
  obtain ⟨y,rfl⟩ : ∃ y,h=y+3 := ⟨h-3,by omega⟩
  rw [show x+2-1=x+1 by omega]
  ring_nf
  omega

theorem Buffer.split (u : Buffer n h M b) (hn : 5 ≤ n) (hb : 2 ≤ b) (hr : 0 < r)
    (hw : (r-1)*(n+((b-1)+h)) < b*M) :
    ∃ k, 0 < k ∧ r ≤ b*k ∧ (k-1)*(n+h) < M ∧ r+k*h ≤ M := by
  let k := (r-1)/b + 1
  have hk : 0 < k := Nat.succ_pos _
  have he : b*(k-1) ≤ r-1 := Nat.mul_div_le _ _
  have hh : r ≤ b*k := by
    have := Nat.mod_lt (r-1) (show 0 < b by omega)
    have := Nat.mod_add_div (r-1) b
    rw [show b*k=b*((r-1)/b)+b by unfold k;ring]
    omega
  let D := n+h+(b-1)
  rw [show n+((b-1)+h)=D by dsimp [D];omega] at hw
  have hl : (k-1)*D < M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right D he).trans_lt hw
  refine ⟨k,hk,hh,(Nat.mul_le_mul_left (k-1) (by unfold D;omega : n+h ≤ D)).trans_lt hl,?_⟩
  have hc : (r-1+k*h)*D < M*D := by
    have ht : h*D ≤ (n-1)*M := u
    have hd : M*D = M*n+M*h+M*(b-1) := by unfold D;ring
    have h₁ : (n-1)*M + M = n*M := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
    have h₂ : M*(b-1)+M = M*b := by rw [← Nat.mul_succ,show (b-1).succ=b by omega]
    have h₃ : (k-1)*D + D = k*D := by rw [← Nat.succ_mul,show (k-1).succ=k by omega]
    have h₄ := congrArg (fun v => v*h) h₃
    nlinarith only [hw,ht,hd,h₁,h₂,h₄,Nat.mul_le_mul_right h hl.le]
  have := Nat.lt_of_mul_lt_mul_right hc
  omega

end RankCompetition.TR05.Jet.MaxAxis
