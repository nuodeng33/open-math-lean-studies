module

public import RankCompetition.TR05.JetMaxThird

/-!
A rounded ordinary load can be propagated across a further factor.
The estimate below is uniform for every omitted largest size at least five.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.MaxAxis

variable {a b c n : ℕ}

def Buffer (n h M a : ℕ) : Prop := h*(n+h+(a-1)) ≤ (n-1)*M

theorem start (hc : 2 ≤ c) (hn : 5 ≤ n) (hcn : c ≤ n) :
    (c+1)*(n+(c+1)+1) ≤ (n-1)*(2*2*c) := by
  by_cases he : c < 5
  · interval_cases c <;> omega
  have hu := Nat.mul_le_mul_left (3*c-1) hcn
  have h : 5 ≤ c := by omega
  have hy : (3*c-1)*c+c=3*c*c := by rw [← Nat.succ_mul,show (3*c-1).succ=3*c by omega]
  have hv : (3*c-1)*n+n=3*c*n := by rw [← Nat.succ_mul,show (3*c-1).succ=3*c by omega]
  have hh : (n-1)*c+c=n*c := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
  nlinarith only [hu,hy,hv,hh,Nat.mul_le_mul_left c h,h]

theorem wider (hc : 2 ≤ c) (hn : 5 ≤ n) (hcn : c ≤ n)
    (hb : 2 ≤ b) (hbc : b ≤ c) :
    (b+c-1)*(n+(b+c-1)+1) ≤ (n-1)*(2*b*c) := by
  have he : n+(b+c-1)+(c+1)+1 ≤ (n-1)*(2*c) := by
    have h' : (n-1)*c+c=n*c := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
    have hx := Nat.mul_le_mul_left (2*c-1) hn
    have hy : (2*c-1)*n+n=2*c*n := by rw [← Nat.succ_mul,show (2*c-1).succ=2*c by omega]
    nlinarith only [h',hx,hy,hc,hbc,(show 2*c-1+1=2*c by omega),
      (show b+c-1+1=b+c by omega)]
  have hm := Nat.mul_le_mul_left (b-2) he
  have hs := start hc hn hcn
  obtain ⟨x,rfl⟩ : ∃ x,b=x+2 := ⟨b-2,by omega⟩
  rw [show x+2-2=x by omega,show x+2+c-1=x+c+1 by omega] at hm
  rw [show x+2+c-1=x+c+1 by omega]
  nlinarith only [hm,hs]

theorem box (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcn : c ≤ n) (hn : 5 ≤ n) :
    Buffer n ((a-1)+(b-1)+(c-1)) (a*b*c) a := by
  let h := (a-1)+(b-1)+(c-1)
  have he : n+2*h+(b+c-1)+1 ≤ (n-1)*(b*c) := by
    have hx := Nat.mul_le_mul (show 2 ≤ b by omega) (show 2 ≤ c by omega)
    have hh : (n-1)*(b*c)+b*c=n*(b*c) := by
      rw [← Nat.succ_mul,show (n-1).succ=n by omega]
    have hm := Nat.mul_le_mul_left (b*c-1) hn
    have hw : (b*c-1)*n+n=b*c*n := by rw [← Nat.succ_mul,show (b*c-1).succ=b*c by omega]
    have ht : 2*h+(b+c-1)+1+6 ≤ 4*b+4*c := by dsimp [h];omega
    nlinarith only [hh,hm,hw,ht,(show b*c-1+1=b*c by omega),
      Nat.mul_le_mul_right c (ha.trans hab),Nat.mul_le_mul_left b (ha.trans (hab.trans hbc))]
  have hm := Nat.mul_le_mul_left (a-2) he
  have hs := wider (by omega) hn hcn (by omega) hbc
  unfold Buffer
  dsimp [h] at hm
  obtain ⟨x,rfl⟩ : ∃ x,a=x+2 := ⟨a-2,by omega⟩
  rw [show x+2-2=x by omega,show x+2-1=x+1 by omega,
    show x+1+(b-1)+(c-1)=x+(b+c-1) by omega] at hm
  rw [show x+2-1=x+1 by omega,show x+1+(b-1)+(c-1)=x+(b+c-1) by omega]
  nlinarith only [hm,hs]

end RankCompetition.TR05.Jet.MaxAxis
