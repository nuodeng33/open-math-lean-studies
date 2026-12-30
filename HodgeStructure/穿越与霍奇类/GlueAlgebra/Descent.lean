import Std

/-!
Relative group argument for KummerInput/176.
Exactness and the two pro-system conditions are explicit hypotheses.
The hypotheses contain no lifting assertion about a given absolute
normalization class. The proof needs no inverse-limit exactness.
-/
namespace Cycle.Descent

universe u

structure Difference (Y : Type u) where
  zero : Y
  add : Y → Y → Y
  sub : Y → Y → Y
  cancel : ∀ x y, add x (sub y x) = y

structure Diagram (X Y : Type u) where
  up : X → Y
  add : X → X → X
  op : Difference Y
  plus : ∀ x y, up (add x y) = op.add (up x) (up y)
  Z : Nat → Type u
  Z' : Nat → Type u
  Zup : ∀ j, Z j → Z' j
  res : ∀ j, X → Z j
  res' : ∀ j, Y → Z' j
  square : ∀ j x, res' j (up x) = Zup j (res j x)
  nextZ : ∀ i j, Z j → Z i
  nextZ' : ∀ i j, Z' j → Z' i
  squareZ : ∀ i j, i ≤ j → ∀ z, Zup i (nextZ i j z) = nextZ' i j (Zup j z)
  resZ' : ∀ i j, i ≤ j → ∀ y, nextZ' i j (res' j y) = res' i y
  A : Nat → Type u
  B : Nat → Type u
  a : ∀ i, A i → X
  b : ∀ i, B i → Y
  rel : ∀ i, A i → B i
  nextB : ∀ i j, B j → B i
  squareRel : ∀ i x, up (a i x) = b i (rel i x)
  forgetB : ∀ i j, i ≤ j → ∀ z, b i (nextB i j z) = b j z
  An : Nat → Type u
  Bn : Nat → Type u
  an0 : ∀ i, An i
  bn0 : ∀ i, Bn i
  neg : ∀ i, An i → Bn i
  nextAn : ∀ i j, An j → An i
  da : ∀ i, Z i → An i
  db : ∀ i, Z' i → Bn i
  edge : ∀ i x, neg i (da i x) = db i (Zup i x)
  daZ : ∀ i j, i ≤ j → ∀ x, nextAn i j (da j x) = da i (nextZ i j x)
  exactA : ∀ i z, da i z = an0 i → ∃ x, res i x = z
  exactB : ∀ i y, db i (res' i y) = bn0 i
  diffB : ∀ i y x, res' i y = res' i x → ∃ z, b i z = op.sub y x

variable {X Y : Type u} (D : Diagram X Y)

def proKernel : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ ∀ x, D.neg j x = D.bn0 j → D.nextAn i j x = D.an0 i

def proCokernel : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ ∀ y, ∃ x, D.rel i x = D.nextB i j y

theorem oneOrder (h : proKernel D) (k : proCokernel D) :
    ∃ t, ∀ y, (∃ z, D.Zup t z = D.res' t y) → ∃ x, D.up x = y := by
  obtain ⟨l,hl,cl⟩ := k 1
  obtain ⟨t,ht,ct⟩ := h l
  refine ⟨t,?_⟩
  rintro y ⟨z,hz⟩
  have h₁ : D.neg t (D.da t z) = D.bn0 t := by
    rw [D.edge,hz,D.exactB]
  have h₂ := ct _ h₁
  rw [D.daZ l t ht] at h₂
  obtain ⟨x₀,hx⟩ := D.exactA l _ h₂
  have h₃ : D.res' l y = D.res' l (D.up x₀) := by
    rw [D.square,hx,D.squareZ l t ht,hz,D.resZ' l t ht]
  obtain ⟨v,hv⟩ := D.diffB l y (D.up x₀) h₃
  obtain ⟨w,hw⟩ := cl v
  refine ⟨D.add x₀ (D.a 1 w),?_⟩
  rw [D.plus,D.squareRel,hw,D.forgetB 1 l hl,hv,D.op.cancel]

theorem actual (h : proKernel D) (k : proCokernel D)
    (y : Y) (onStages : ∀ t, ∃ z, D.Zup t z = D.res' t y) :
    ∃ x, D.up x = y := by
  obtain ⟨t,ht⟩ := oneOrder D h k
  exact ht y (onStages t)

#print axioms oneOrder
#print axioms actual


/-- The normalization ambiguity on signed classes, using the positive
relative group at a single cofinal order. Operators fact and wact already
include the fixed integral multiplier. -/
structure Projection (D : Diagram X Y) where
  zero : X
  azero : ∀ i, D.A i
  bzero : ∀ i, D.B i
  absZero : ∀ i, D.a i (azero i) = zero
  nextA : ∀ i j, D.A j → D.A i
  forgetA : ∀ i j, i ≤ j → ∀ z, D.a i (nextA i j z) = D.a j z
  P : X → X
  fact : ∀ i, D.A i → D.A i
  fc : ∀ i, D.B i → D.B i
  cP : X → X
  factRel : ∀ i z, D.rel i (fact i z) = fc i (D.rel i z)
  factAbs : ∀ i z, D.a i (fact i z) = cP (D.a i z)
  W : Nat → Type u
  W' : Type u
  wact : ∀ i, W i → W i
  bd : ∀ i, W i → D.B i
  wres : ∀ i, W' → W i
  bdP : ∀ i x, fc i (bd i x) = bd i (wact i x)
  bd0 : ∀ i x, bd i (wres i x) = bzero i
  recover : ∀ i z, D.b i z = D.op.zero → ∃ y, bd i y = z
  upstairs : ∀ i x, D.res i x = D.res i zero → ∃ z, D.a i z = x
  upP : ∀ x, D.up x = D.op.zero → D.up (P x) = D.op.zero
  prop : ∀ x, D.res 1 x = D.res 1 zero → ∀ i, D.res i (P x) = D.res i zero
  liftP : ∀ i x, ∃ y, wres i y = wact i x

variable (Q : Projection D)

def relKernel : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ ∀ x, D.rel j x = Q.bzero j → Q.nextA i j x = Q.azero i

theorem projected (hk : relKernel D Q) (x : X) (hx : D.up x = D.op.zero)
    (hz : D.res 1 x = D.res 1 Q.zero) : Q.cP (Q.P x) = Q.zero := by
  obtain ⟨t,ht,ct⟩ := hk 1
  obtain ⟨z,hz'⟩ := Q.upstairs t _ (Q.prop x hz t)
  have h₁ : D.b t (D.rel t z) = D.op.zero := by
    rw [← D.squareRel,hz',Q.upP x hx]
  obtain ⟨y,hy⟩ := Q.recover t _ h₁
  obtain ⟨w,hw⟩ := Q.liftP t y
  have h₂ : D.rel t (Q.fact t z) = Q.bzero t := by
    rw [Q.factRel,← hy,Q.bdP,← hw,Q.bd0]
  have h₃ := congrArg (D.a 1) (ct _ h₂)
  rw [Q.forgetA 1 t ht,Q.factAbs,hz',Q.absZero] at h₃
  exact h₃

#print axioms projected

end Cycle.Descent
