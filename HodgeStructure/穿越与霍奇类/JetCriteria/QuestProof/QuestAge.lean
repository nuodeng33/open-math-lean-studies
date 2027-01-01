import QuestLift

namespace Quest

theorem firstMass (x y h : Int) (ht : 171*h ≤ 18*(x+y)+12*h) :
    53*h ≤ 12*x ∨ 53*h ≤ 12*y := by omega

def discrete (x h : Int) : Prop :=
  x=2*h ∨ x=h ∨ 3*x ≤ 2*h

theorem largeFour (a b c d h : Int) (hp : 0<h) (hm : 53*h ≤ 12*(a+b+c+d))
    (ha : discrete a h) (hb : discrete b h) (hc : discrete c h) (hd : discrete d h)
    (order : d ≤ c ∧ c ≤ b ∧ b ≤ a) :
    a=2*h ∧ (b=2*h ∨ b=h ∧ c=h) := by
  unfold discrete at *
  omega

def rem60 (x y : Nat) : Nat := (170-x-y)%60

def score80 (a : Nat) : Int :=
   if a==0 then 0 else
     240-Int.ofNat (a%60 + 7*a%60 + 13*a%60 + 19*a%60 +
        31*a%60 + 37*a%60 + 43*a%60 + 49*a%60)

def goodSmall (x y : Nat) : Bool :=
  let z := rem60 x y
  decide (12*score80 z < 5*80) || z == 10 ||
    (((x == 20 || x == 5 || x == 35) && y%5 != 0) ||
      ((y == 20 || y == 5 || y == 35) && x%5 != 0))

theorem oneBig :
    [20,5,35,2,14,26,38].all (fun x => [20,5,35,2,14,26,38].all
         (fun y => goodSmall x y)) = true := by decide +kernel

theorem twoBig : ∀ x y : Fin 12, 0 < x.val → 0 < y.val → x.val ≤ y.val →
    (x.val+y.val)%12 = 8 →
    5*80 ≤ 12*(score80 (5*x.val) + score80 (5*y.val)) →
    (x.val=1 ∧ y.val=7) ∨ (x.val=2 ∧ y.val=6) ∨ (x.val=4 ∧ y.val=4) := by
  decide +kernel

end Quest
