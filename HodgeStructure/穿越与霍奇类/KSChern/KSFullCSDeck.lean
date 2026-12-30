import KSFullCSPrimitive

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

structure Deck (N : Type*) [Fintype N] [DecidableEq N] where
  change : (C → ℤ) → Values N
  regular : ∀ n, ContDiff ℝ ∞ (change n)
  invertible : ∀ n x, IsUnit (change n x)
  cocycle : ∀ a b x, change a (x+lattice b) * change b x = change (a+b) x

structure Descends (G : Deck N) (A : Forms N) : Prop where
  smoothness : smooth A
  metric : skew A
  overlap : ∀ n, comparison A (shifted (lattice n) A) (G.change n)

theorem conjugatePair {g X Y U W : End N} (r : IsUnit g) (h : U*g=g*X) (k : W*g=g*Y) :
    pair U W = pair X Y := by
  obtain ⟨a,rfl⟩ := r
  have e : U*W=(a:End N)*(X*Y)*(a⁻¹ : (End N)ˣ) := by
    rw [←Matrix.mul_assoc,←h,Matrix.mul_assoc U,←k,
       Matrix.mul_assoc U,Matrix.mul_assoc W,Units.mul_inv,mul_one]
  rw [pair,pair,e,tauAt,tauAt,Matrix.trace_mul_comm,
    ←Matrix.mul_assoc,Units.inv_mul,one_mul]

variable {G : Deck N} {A B : Forms N}

theorem Descends.covariance (a : Descends G A) (n : C → ℤ) (u v x : V) :
    field A u v (x + lattice n) * G.change n x = G.change n x * field A u v x := by
  have q := comparisonField a.smoothness (shiftedSmooth a.smoothness (lattice n))
    (a.overlap n) (G.regular n) u v
  have p := congrFun q x
  rw [Pi.mul_apply,shiftedField a.smoothness,Pi.mul_apply] at p
  exact p

theorem differenceDeck (a : Descends G A) (b : Descends G B)
    (n : C → ℤ) (u x : V) :
    (A-B) u (x+lattice n) * G.change n x = G.change n x * (A-B) u x := by
  have e (Y : Forms N) (y : Descends G Y) :
      Y u (x+lattice n) * G.change n x + dd u (G.change n) x = G.change n x * Y u x :=
    congrFun (y.overlap n u) x
  rw [LinearMap.sub_apply,Pi.sub_apply,Pi.sub_apply,sub_mul,mul_sub,←e A a,←e B b]
  abel

theorem midpointDeck (a : Descends G A) (b : Descends G B)
    (n : C → ℤ) : comparison (midpoint A B) (shifted (lattice n) (midpoint A B)) (G.change n) := by
  intro u
  funext x
  have e (Y : Forms N) (y : Descends G Y) :
      Y u (x+lattice n) * G.change n x + dd u (G.change n) x = G.change n x * Y u x :=
    congrFun (y.overlap n u) x
  simp only [Pi.add_apply,Pi.mul_apply,shiftedAt,midpoint,LinearMap.smul_apply,
    LinearMap.add_apply,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,←e A a,←e B b]
  module

theorem Descends.mid (a : Descends G A) (b : Descends G B) : Descends G (midpoint A B) := by
  refine ⟨a.smoothness.mid b.smoothness,?_,midpointDeck a b⟩
  intro u x
  simp only [midpoint,LinearMap.smul_apply,LinearMap.add_apply,Pi.smul_apply,Pi.add_apply,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_add,a.metric u x,b.metric u x,star_trivial,
    neg_add,←smul_neg]

end
end KSChern
