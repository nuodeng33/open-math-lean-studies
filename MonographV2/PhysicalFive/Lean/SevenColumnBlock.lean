import SevenColumnDigits

/-! One word carries the 39 linear columns and the two mixed paths
z+t k and z+t k+t² y. The nonnegative bound is independent of the column. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxRecDepth 7400
set_option maxHeartbeats 1050000

structure Block where
  x : ℕ
  g : ℕ
  m : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  r : ℕ
  s : ℕ

namespace Block

def val (n : ℕ) : Block := ⟨n,0,0,0,0,0,0,0⟩
def add (a b : Block) : Block :=
  ⟨(a.x+b.x)%421,a.g+b.g,a.m+b.m,(a.d+b.d)%421,(a.e+b.e)%421,
    (a.f+b.f)%421,(a.r+b.r)%421,(a.s+b.s)%421⟩

def mul (a b : Block) : Block :=
  ⟨(a.x*b.x)%421,a.x*b.g+b.x*a.g,a.x*b.m+b.x*a.m,(a.x*b.d+a.d*b.x)%421,
    (a.x*b.e+2*a.d*b.d+a.e*b.x)%421,
    (a.x*b.f+3*a.d*b.e+3*a.e*b.d+a.f*b.x)%421,
    (a.x*b.r+2*a.d*b.d+a.r*b.x)%421,
    (a.x*b.s+3*a.d*b.r+3*a.r*b.d+a.s*b.x)%421⟩

def neg (a : Block) : Block := (val 420).mul a
def sub (a b : Block) : Block := a.add b.neg

structure Check (j : ℕ) (a : Block) (b c d : Jet) : Prop where
  first : (a.x : K) = b.x
  linear : Columns.Holds j a.g a.m b.d
  left : (⟨a.x,a.d,a.e,a.f⟩ : Jet) = c
  right : (⟨a.x,a.d,a.r,a.s⟩ : Jet) = d

theorem cast_mod (n : ℕ) : ((n%421:ℕ) : K) = n := ZMod.natCast_mod _ _

namespace Check
variable {j : ℕ} {a b : Block} {g k y u v w : Jet}

theorem val (n : ℕ) :
    Check j (Block.val n) (Jet.val n) (Jet.val n) (Jet.val n) :=
  ⟨rfl,Columns.Holds.zero,rfl,rfl⟩

theorem add (h : Check j a g k y) (l : Check j b u v w) :
    Check j (a.add b) (g.add u) (k.add v) (y.add w) := by
  refine ⟨?_,h.linear.add l.linear,?_,?_⟩
  · simp only [Block.add,Jet.add,cast_mod,Nat.cast_add,h.first,l.first]
  · rw [← h.left,← l.left]
    simp only [Block.add,Jet.add,cast_mod,Nat.cast_add]
  rw [← h.right,← l.right]
  simp only [Block.add,Jet.add,cast_mod,Nat.cast_add]

theorem mul (h : Check j a g k y) (l : Check j b u v w) :
    Check j (a.mul b) (g.mul u) (k.mul v) (y.mul w) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Block.mul,Jet.mul,cast_mod,Nat.cast_mul,h.first,l.first]
  · have e := (l.linear.mul a.x).add (h.linear.mul b.x)
    rw [h.first,l.first,mul_comm u.x] at e
    exact e
  · rw [← h.left,← l.left]
    simp only [Block.mul,Jet.mul,cast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [← h.right,← l.right]
  simp only [Block.mul,Jet.mul,cast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem minus (z : Jet) : (Jet.val (420:ℕ)).mul z = z.neg := by
  have h : ((420:ℕ) : K) = -1 := by decide
  rw [h]
  simp [Jet.val,Jet.mul,Jet.neg]

theorem neg (h : Check j a g k y) : Check j a.neg g.neg k.neg y.neg := by
  have ht := (val 420).mul h
  rw [minus,minus,minus] at ht
  exact ht

theorem sub (h : Check j a g k y) (l : Check j b u v w) :
    Check j (a.sub b) (g.sub u) (k.sub v) (y.sub w) := by
  simpa only [Block.sub,Jet.sub,Jet.add,Jet.neg,sub_eq_add_neg] using h.add l.neg

#print axioms mul
#print axioms sub
end Check
end Block
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
