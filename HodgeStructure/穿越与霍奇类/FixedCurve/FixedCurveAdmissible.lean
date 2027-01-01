import FixedCurveReturn

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} (T : Transfer F.flip B Q)

structure Cycles (T : Transfer F.flip B Q) where
  src : Submodule ℚ A
  double : Submodule ℚ S
  mid : Submodule ℚ V
  blown : Submodule ℚ B
  tgt : Submodule ℚ Q
  d : ∀ x ∈ src, D.d x ∈ double
  l : ∀ x ∈ src, D.l x ∈ double
  r : ∀ x ∈ src, D.r x ∈ double
  t : ∀ y ∈ double, D.t y ∈ src
  u : ∀ y ∈ double, D.u y ∈ src
  v : ∀ y ∈ double, D.v y ∈ src
  left : ∀ y ∈ double, G.a y ∈ mid
  right : ∀ y ∈ double, G.b y ∈ mid
  fst : ∀ z ∈ mid, G.t z ∈ double
  snd : ∀ z ∈ mid, G.u z ∈ double
  lift : ∀ z ∈ mid, T.lift z ∈ blown
  back : ∀ z ∈ blown, T.back z ∈ mid
  down : ∀ z ∈ blown, T.down z ∈ tgt
  up : ∀ z ∈ tgt, T.up z ∈ blown

end FixedCurve
