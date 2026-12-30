import IsoChernRealization

/-! Tests of the entire rational Betti class on the even cohomology of
the marked surfaces. Keeping degree four on every surface is important
for ruling out components invisible to the square-zero coordinate tests. -/
noncomputable section
namespace IsoChern
open IsoMukai

abbrev Trilinear (R V : Type*) [AddCommGroup R] [AddCommGroup V] :=
  M ℤ R →ₗ[ℤ] M ℤ R →ₗ[ℤ] M ℤ R →ₗ[ℤ] V

variable {R : Type*} [AddCommGroup R] [Module ℤ R]

def piece (i : ℕ) (x : M ℤ R) : M ℤ R :=
  match i with
  | 0 => (x.1,0,0)
  | 1 => incl x.2.2
  | 2 => (0,x.2.1,0)
  | _+3 => 0

def Graded (n : ℕ) (f : Trilinear R ℚ) : Prop :=
  ∀ i j k : ℕ, n+i+j+k ≠ 6 → ∀ x y z : M ℤ R,
    f (piece i x) (piece j y) (piece k z) = 0

omit [Module ℤ R] in
theorem decompose (x : M ℤ R) :
    x = (piece 0 x + piece 1 x) + x.2.1 • pt := by
  simp [piece, incl, pt]

omit [Module ℤ R] in
theorem only_middle {f : Trilinear R ℚ} (g : Graded 3 f)
    (a : ∀ y z, f pt y z = 0) (b : ∀ x z, f x pt z = 0) (c : ∀ x y, f x y pt = 0)
    (x y z : M ℤ R) : f x y z = f (incl x.2.2) (incl y.2.2) (incl z.2.2) := by
  calc
    f x y z =
      f (piece 0 x + piece 1 x) (piece 0 y + piece 1 y) (piece 0 z + piece 1 z) := by
        conv_lhs => rw [decompose x, decompose y, decompose z]
        simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
          a,b,c,smul_zero,add_zero]
    _ = _ := by
      simp only [map_add, LinearMap.add_apply, g 0 0 0 (by decide), g 0 0 1 (by decide),
        g 0 1 0 (by decide), g 0 1 1 (by decide), g 1 0 0 (by decide),
        g 1 0 1 (by decide), g 1 1 0 (by decide), zero_add]
      rfl

namespace Space
variable {K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]
  {S : Space K B} {m : ℤ} {e : Index R → S.Eval}

structure Kunneth (e : Index R → S.Eval) where
  test : B →+ Trilinear R ℚ
  degree : ∀ n u, Graded n (test (S.ch n u))
  a : ∀ u y z, test (S.p u) pt y z = test u pt y z
  b : ∀ u x z, test (S.q u) x pt z = test u x pt z
  c : ∀ u x y, test (S.r u) x y pt = test u x y pt
  middle : ∀ u x y z, test u (incl x) (incl y) (incl z) = (e (x,y,z)).read u

namespace Kunneth
variable (k : Kunneth e)

omit [Module ℤ R] in
theorem delta (P : S.Pair m) (x y z : M ℤ R) :
    k.test (S.ch 3 P.x) x y z = (e (x.2.2,y.2.2,z.2.2)).read (S.ch 3 P.x) := by
  refine (only_middle (k.degree 3 P.x) ?_ ?_ ?_ x y z).trans (k.middle _ _ _ _)
  · intro v w
    rw [Pair.x, Cross.delta_map _ _ _ S.p.toAddMonoidHom S.q.toAddMonoidHom
      S.r.toAddMonoidHom (S.ch 3) (S.fa 3) (S.fb 3) (S.fc 3), Cross.delta, Cross.step]
    change k.test (_ - S.p _) pt v w = 0
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, k.a, sub_self]
  · intro u w
    rw [Pair.x, Cross.delta_map _ _ _ S.p.toAddMonoidHom S.q.toAddMonoidHom
      S.r.toAddMonoidHom (S.ch 3) (S.fa 3) (S.fb 3) (S.fc 3), Cross.delta,
      Cross.step_comm S.p.toAddMonoidHom S.q.toAddMonoidHom S.pq, Cross.step]
    change k.test (_ - S.q _) u pt w = 0
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, k.b, sub_self]
  · intro u v
    rw [P.delta, Cross.step]
    change k.test (_ - S.r _) u v pt = 0
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, k.c, sub_self]

end Kunneth
end Space
end IsoChern
