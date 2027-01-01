import QuestJoin

namespace Quest
set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

def Label.big (t : Label) (q : Nat) : List Nat :=
  if q == 2 then t.x2 else t.x5

def bounded (t : Label) : Bool :=
   (List.range 114).all (fun x => J t.row x != 4096 || t.lo.contains x) &&
    [2,5].all (fun q => (List.range (114*q)).all (fun x =>
      x%q == 0 || scaled q t.row x != 8192 || (t.big q).contains x))

def bad (q x y z a b : Nat) : Bool :=
   (List.range (114*q)).any (fun s =>
      violates (114*q) (q*x) (q*y) (q*z) a b s)

def miss (t : Label) (q x y z a b : Nat) : Bool :=
  (q*(x+y+z)+a+b)%(114*q) != 0 ||
    4*(t.need - J probe x - J probe y - J probe z) !=
      scaled q probe a + scaled q probe b ||
    bad q x y z a b

def rejects (t : Label) (q : Nat) : Bool :=
   t.lo.all fun x => t.lo.all fun y => decide (y<x) ||
       t.lo.all fun z => decide (z<y) ||
           (t.big q).all fun a => (t.big q).all fun b => decide (b<a) ||
                       miss t q x y z a b

theorem boundRows : tickets.all bounded = true := by decide +kernel

theorem noJoint : tickets.all (fun t => [2,5].all (rejects t)) = true := by decide +kernel

end Quest
