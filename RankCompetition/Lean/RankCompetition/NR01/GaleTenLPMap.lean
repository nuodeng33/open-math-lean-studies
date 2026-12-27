module

public import RankCompetition.NR01.GaleTenLPData
public import RankCompetition.NR01.CapFeatures

/-!
# The incidence address of each possible hidden name
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Forty.Check (mass)

def correctAt (p x s : ℕ) : Bool :=
  if x < 512 then
    let a := (List.range 30).filter fun i => core p i == x
    if s = 0 then a == [] else s/32 == 31 && a == [s%32]
  else
    let a := containing p (x%512)
    if s = 0 then a == [] else s/32 != 31 && a == [s%32,s/32] &&
      core p (s%32) != core p (s/32)

def relevant (p d : ℕ) : Bool :=
  (List.range 1024).all fun x => mass x != 5 || correctAt p x (steer d x)

def catalogued (p d : ℕ) (ns : List ℕ) : Bool :=
  (List.range 30).all (fun i => (keys (core p i)).length == 5) &&
    namesFit p ns && relevant p d

def cutAt (sh : Chunk) (i : ℕ) := (sh.2 >>> (32*i)) % 2^32

end RankCompetition.NR01.Odd.Ten.Verify.Triples
