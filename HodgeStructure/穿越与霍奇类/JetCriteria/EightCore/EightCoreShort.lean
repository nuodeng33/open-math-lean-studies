import EightCoreBase

set_option maxHeartbeats 5000000
set_option maxRecDepth 3000
namespace EightCore

-- After one large positive test, there are at most 85 possible
-- first residues of a cancelling pair. The second one is forced.
def blockedAt (i u a : Nat) : Bool :=
  let b := 1680 - total (unpack i) u - a
  [11,13,17,19,23,29,37,41,43,47].any fun v =>
    Nat.gcd (u*v) 420 == 1 &&
        total (unpack i) (u*v) + (a*v)%420 + (b*v)%420 != 1680

def blocked (i u : Nat) : Bool :=
  (List.range (1681 - total (unpack i) u)).all (blockedAt i u)

def joint (i j : Nat) : Bool :=
  decide (2 < gaps (unpack i) (unpack j)) ||
    [1,11,17,23,29,31,37,41,43,53,59,79,97].any fun u =>
      Nat.gcd u 420 == 1 &&
        decide (2940 < total (unpack i) u + total (unpack j) u)

theorem short_pairs : small.all (fun r => blocked r.1 r.2) = true := by
  decide +kernel

theorem short_joint : small.all (fun r => small.all (fun k => joint r.1 k.1)) = true := by
  decide +kernel

end EightCore
