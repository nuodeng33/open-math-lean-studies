namespace PrymSplit

def wt (q : Bool) := if q then 2 else 0

theorem twoPairs (p q : Bool) (nonzero : p = true ∨ q = true) :
    wt p + wt q + wt (xor p q) = 4 := by
  cases p <;> cases q <;> simp [wt] at *

theorem fourCosets (p q a b c d : Nat)
    (twist : 0 < p+q) (hp : p ≤ 1) (hq : q ≤ 1)
    (na : a ≤ 2) (nb : b ≤ 2) (nc : c ≤ 2) (nd : d ≤ 2)
    (total : a+b+c+d=8) :
    (if p=1 then b else 0)+(if q=1 then c else 0)+
      (if xor (decide (p=1)) (decide (q=1)) then d else 0) = 4 := by
  have hb : b=2 := by omega
  have hc : c=2 := by omega
  have hd : d=2 := by omega
  have h := twoPairs (decide (p=1)) (decide (q=1)) (by simp; omega)
  simpa only [hb,hc,hd,wt,decide_eq_true_eq] using h

theorem factors (p q a b c d f g : Nat)
    (twist : 0 < p+q) (hp : p ≤ 1) (hq : q ≤ 1)
    (na : a ≤ 2) (nb : b ≤ 2) (nc : c ≤ 2) (nd : d ≤ 2)
    (total : a+b+c+d=8)
    (fixed : f=2*((if p=1 then b else 0)+(if q=1 then c else 0)+
      (if xor (decide (p=1)) (decide (q=1)) then d else 0)))
    (rh : (8:Int) = 2*(2*(g:Int)-2)+f) :
    f=8 ∧ g=1 := by
  have h := fourCosets p q a b c d twist hp hq na nb nc nd total
  omega

end PrymSplit