import IsoChernLow

/-! Work in a ring of classes with tensor powers of the twist. Ordinary
classes embed into this ring. Objects of the fixed twist form an additive
subgroup and multiplying one by the dual of another has weight zero. -/

noncomputable section
namespace IsoChern.Space

variable {K B T : Type*} [CommRing K] [CommRing B] [Algebra ℚ B] [CommRing T]
  {S : Space K B}

structure Twist (S : Space K B) (T : Type*) [CommRing T] where
  inc : K →+* T
  inj : Function.Injective inc
  dual : T →+* T
  dd : Function.Involutive dual
  rank : T →+* ℤ
  a : T →+* T
  b : T →+* T
  ab : Function.Commute a b
  ad : Function.Commute a dual
  bd : Function.Commute b dual
  dual_inc : ∀ x, inc (S.dual x) = dual (inc x)
  rank_inc : ∀ x, rank (inc x) = S.rank x
  a_inc : ∀ x, inc (S.a x) = a (inc x)
  b_inc : ∀ x, inc (S.b x) = b (inc x)
  rank_dual : ∀ x, rank (dual x) = rank x
  rank_a : ∀ x, rank (a x) = rank x
  one : AddSubgroup T
  pull : ∀ x ∈ one, a x ∈ one
  ordinary : ∀ x ∈ one, ∀ y ∈ one, x * dual y ∈ Set.range inc

namespace Twist
variable (W : S.Twist T)

/-- The first and second pullbacks of the same twisted object restrict
to the same object on the last surface. -/
structure Copies (W : S.Twist T) where
  L : T
  R : T
  left : L ∈ W.one
  right : R ∈ W.one
  bL : W.b L = L
  aR : W.a R = R
  agree : W.a L = W.b R

def ordinaryProduct (x y : T) (hx : x ∈ W.one) (hy : y ∈ W.one) : K :=
  (W.ordinary x hx y hy).choose

theorem inc_product (x y : T) (hx : x ∈ W.one) (hy : y ∈ W.one) :
    W.inc (W.ordinaryProduct x y hx hy) = x * W.dual y :=
  (W.ordinary x hx y hy).choose_spec

namespace Copies
variable {W : S.Twist T} (C : W.Copies)

def A := W.a C.L
theorem mem : C.A ∈ W.one := W.pull C.L C.left

theorem aA : W.a C.A = C.A := by rw [A, C.agree, W.ab C.R, C.aR]
theorem bA : W.b C.A = C.A := by rw [A, ← W.ab C.L, C.bL]

def E := W.ordinaryProduct C.L C.R C.left C.right
def F := W.ordinaryProduct C.L C.A C.left C.mem
def G := W.ordinaryProduct C.R C.A C.right C.mem
def H := W.ordinaryProduct C.A C.A C.mem C.mem

theorem incE : W.inc C.E = C.L * W.dual C.R := W.inc_product _ _ _ _
theorem incF : W.inc C.F = C.L * W.dual C.A := W.inc_product _ _ _ _
theorem incG : W.inc C.G = C.R * W.dual C.A := W.inc_product _ _ _ _
theorem incH : W.inc C.H = C.A * W.dual C.A := W.inc_product _ _ _ _

theorem identity : C.E * C.H = C.F * S.dual C.G := by
  apply W.inj
  rw [map_mul, map_mul, W.dual_inc, C.incE, C.incH, C.incF, C.incG, map_mul, W.dd C.A]
  ring

theorem self : S.dual C.H = C.H := by
  apply W.inj
  rw [W.dual_inc, C.incH, map_mul, W.dd C.A, mul_comm]

theorem rankH : S.rank C.H = W.rank C.L ^ 2 := by
  rw [← W.rank_inc, C.incH, map_mul, W.rank_dual, A, W.rank_a, pow_two]

def pair : S.Pair (W.rank C.L) where
  E := C.E
  F := C.F
  G := C.G
  H := C.H
  identity := C.identity
  self := C.self
  rank := C.rankH
  bF := by
    apply W.inj
    rw [W.b_inc, C.incF, map_mul, C.bL, W.bd C.A, C.bA]
  aG := by
    apply W.inj
    rw [W.a_inc, C.incG, map_mul, C.aR, W.ad C.A, C.aA]
  aH := by
    apply W.inj
    rw [W.a_inc, C.incH, map_mul, C.aA, W.ad C.A, C.aA]
  bH := by
    apply W.inj
    rw [W.b_inc, C.incH, map_mul, C.bA, W.bd C.A, C.bA]

end Copies
end Twist
end IsoChern.Space
