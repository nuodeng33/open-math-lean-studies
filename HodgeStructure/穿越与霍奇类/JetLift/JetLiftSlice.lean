import JetLiftCompatible

namespace JetLift

/-- A restriction out of the ambient filtered complex. Two successive
arrows in the cohomology exact sequence are used in both degrees. -/
structure Slice (A E L U : Type*) [AddCommGroup A] [AddCommGroup E]
    [AddCommGroup L] [AddCommGroup U] where
  rel : L →+ A
  res : A →+ E
  next : E →+ U
  onRel : ∀ y, res (rel y) = 0
  onRes : ∀ x, next (res x) = 0
  toRel : ∀ x, res x = 0 → ∃ y, rel y = x
  toRes : ∀ z, next z = 0 → ∃ x, res x = z

variable {A E L U E' L' U' G W : Type*} [AddCommGroup A] [AddCommGroup E]
    [AddCommGroup L] [AddCommGroup U] [AddCommGroup E'] [AddCommGroup L']
    [AddCommGroup U'] [AddCommGroup G] [AddCommGroup W]
    (S : Slice A E L U) (T : Slice A E' L' U')

/-- Quotient by the high log forms is an isomorphism in this degree
if the lower projection is onto one degree earlier and injective here. -/
structure Flank (B : Type*) [AddCommGroup B] where
  M : Type*
  P : Type*
  J : Type*
  D : Type*
  fromLow : P → B
  intoLog : B → J
  bound : M → P
  project : J → D
  trivial : J
  value : D
  inj : ∀ t, project t = value → t = trivial
  onto : Function.Surjective bound
  zeroLeft : ∀ t, fromLow (bound t) = 0
  zeroRight : ∀ t, project (intoLog t) = value
  exact : ∀ t, intoLog t = trivial → ∃ c, fromLow c = t

theorem flank_zero (R : Flank G) (t : G) : t = 0 := by
  obtain ⟨p,rfl⟩ := R.exact t (R.inj _ (R.zeroRight t))
  obtain ⟨m,rfl⟩ := R.onto p
  exact R.zeroLeft m

theorem detected (R : Flank G) (f : L →+ G) (h : G →+ A)
    (through : ∀ t, h (f t) = S.rel t) : Function.Injective S.res := by
  intro x y hxy
  obtain ⟨u,hu⟩ := S.toRel (x-y) (by rw [map_sub,hxy,sub_self])
  apply sub_eq_zero.mp
  rw [← hu,← through,flank_zero R (f u),map_zero]

theorem transferred (R : Flank W) (tr : E' →+ E)
    (natural : ∀ a, tr (T.res a) = S.res a) (f : U' →+ W) (h : W →+ U)
    (through : ∀ t, S.next (tr t) = h (f (T.next t))) :
    ∀ z, (∃ t, tr t = z) ↔ ∃ x, S.res x = z := by
  intro z
  constructor
  · rintro ⟨t,rfl⟩
    apply S.toRes
    rw [through,flank_zero R (f (T.next t)),map_zero]
  · rintro ⟨a,rfl⟩
    exact ⟨T.res a,natural a⟩

theorem transferred_unique (RG : Flank G) (a : L →+ G) (b : G →+ A)
    (hg : ∀ t, b (a t) = S.rel t)
    (RW : Flank W) (tr : E' →+ E)
    (natural : ∀ x, tr (T.res x) = S.res x)
    (f : U' →+ W) (h : W →+ U)
    (hw : ∀ t, S.next (tr t) = h (f (T.next t))) (t : E') :
    ∃! x, S.res x = tr t := by
  obtain ⟨x,hx⟩ := (transferred S T RW tr natural f h hw (tr t)).mp ⟨t,rfl⟩
  exact ⟨x,hx,fun y hy => detected S RG a b hg (hy.trans hx.symm)⟩

end JetLift
