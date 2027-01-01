import CoinFamily
open CoinWord CoinRule CoinFamily
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace CoinSixtyEight

def validRow (r : Row) : Bool :=
  r.number>0 && r.point.length==3 && r.point.any (fun x => x != 0) &&
  (List.range 3).all (fun i =>
    r.point[i]?.getD 0 != 100 || (List.range i).all (fun j => r.point[j]?.getD 0 == 0))

def threeCounts (rs : List Row) (f : Int → Nat) : List Nat :=
  (List.range 3).map (fun i => degree rs i f)

def three (ts : List Triple) (rs : List Row)
    (degrees : List Nat) (g genus : Nat) : Bool :=
  ts.length==3 && ts.all (Triple.valid 68) &&
  (word ts).all (fun x => 0<x && x<68) &&
  rs.all validRow &&
  degrees.all (fun x => 0<x) && threeCounts rs overZero == degrees &&
  threeCounts rs overPole == degrees && threeCounts rs overOne == degrees &&
  rs.foldl (fun h r => Nat.gcd h (r.weight ts)) 68 == 1 &&
  gcdTotal 68 ts rs == g && 68*degrees.sum < g &&
  2*genus + 2*68 + g == 68*(rs.map Row.number).sum + 2

def left : List Triple := [⟨5,62,1⟩,⟨13,48,7⟩,⟨61,34,41⟩]
def right : List Triple := [⟨47,60,29⟩,⟨21,34,13⟩,⟨57,1,10⟩]

def leftRows : List Row :=
  [⟨9,[0,100,0]⟩,⟨9,[0,-1,1]⟩,⟨3,[0,1,-3]⟩,
   ⟨2,[-1,2,-1]⟩,⟨11,[0,0,100]⟩,⟨2,[1,0,0]⟩,⟨2,[100,1,1]⟩]
def rightRows : List Row :=
  [⟨5,[-1,-3,0]⟩,⟨13,[100,0,0]⟩,⟨2,[-2,1,1]⟩,
   ⟨13,[1,1,0]⟩,⟨2,[-2,0,-1]⟩,⟨15,[0,100,0]⟩,⟨2,[0,0,100]⟩]

def target : List Nat := word left ++ (word right).map (fun x => 9*x%68)

theorem tag : test 68 [15,19] target=true := by
  decide +kernel

theorem leftCheck : three left leftRows [2,9,11] 1500 475=true := by
  decide +kernel

theorem rightCheck : three right rightRows [13,15,2] 2060 671=true := by
  decide +kernel

theorem conclusion :
    (balanced 68 target=true ∧ ¬ Made 68 target) ∧
    Nat.gcd 9 68 = 1 ∧
    three left leftRows [2,9,11] 1500 475=true ∧
    three right rightRows [13,15,2] 2060 671=true :=
  ⟨excluded tag, by decide, leftCheck, rightCheck⟩

end CoinSixtyEight
