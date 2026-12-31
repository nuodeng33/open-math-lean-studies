import QuaternionSpan

noncomputable section

namespace QuaternionReturn

variable {X Y Z : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]

def Lifted (S : Submodule ℂ Y) (H : Y →ₗ[ℂ] Y) (y : Y) : Prop :=
  ∃ u v : Y, H (H u) = 0 ∧ H (H y) = y ∧ H (H v) = (4:ℂ) • v ∧ u + y + v ∈ S

def LiftedPair (S : Submodule ℂ Y) (H : Y →ₗ[ℂ] Y)
    (readout : X → Y →ₗ[ℂ] Z) (f : Plane →ₗ[ℂ] X →ₗ[ℂ] Z)
    (R P : Plane) (back : Bool) : Prop :=
  ∃ (y z : Y) (T : X → X), Lifted S H y ∧ Lifted S H z ∧ Function.Surjective T ∧ ∀ x,
    readout x y = f (sumSheet R P back) x + f (diffSheet R P back) (T x) ∧
    readout x z = f (sumSheet R P back) x - f (diffSheet R P back) (T x)

theorem transfer {S : Submodule ℂ Y} {H : Y →ₗ[ℂ] Y}
    (hs : ∀ u ∈ S, H u ∈ S)
    {readout : X → Y →ₗ[ℂ] Z} {W : Submodule ℂ Z}
    (hr : ∀ x y, y ∈ S → readout x y ∈ W)
    {f : Plane →ₗ[ℂ] X →ₗ[ℂ] Z} {R P : Plane} {back : Bool}
    (h : LiftedPair S H readout f R P back) :
    Seen W f R P back := by
  obtain ⟨y,z,T,⟨a,c,ha,hy,hc,hac⟩,⟨b,d,hb,hz,hd,hbd⟩,ht,he⟩ := h
  have ty := isolate S H hs ha hy hc hac
  have tz := isolate S H hs hb hz hd hbd
  refine ⟨T,ht,fun x => ?_⟩
  rw [← (he x).1,← (he x).2]
  exact ⟨hr x y ty,hr x z tz⟩

theorem obtain_all {S : Submodule ℂ Y} {H : Y →ₗ[ℂ] Y}
    (hs : ∀ u ∈ S, H u ∈ S)
    {readout : X → Y →ₗ[ℂ] Z} {W : Submodule ℂ Z}
    (hr : ∀ x y, y ∈ S → readout x y ∈ W)
    {f : Plane →ₗ[ℂ] X →ₗ[ℂ] Z} {a b : Bool}
    (ha : LiftedPair S H readout f A 1 a) (hb : LiftedPair S H readout f B C b) :
    ∀ L x, f L x ∈ W :=
  cross_full W f a b (transfer hs hr ha) (transfer hs hr hb)

end QuaternionReturn
