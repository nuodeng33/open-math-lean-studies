import KSFullOuterSlice

namespace KSOuter
open KSSeed Finset
open scoped Matrix
noncomputable section

theorem allChanges {I A X : Type*} [Fintype I] [DecidableEq I]
    (f : (I → A) → X) (p : ∀ z i y, f (Function.update z i y) = f z) (z w : I → A) :
    f w = f z := by
  let fill := fun (S : Finset I) (i : I) => if i ∈ S then w i else z i
  have h (S : Finset I) : f (fill S) = f z := by
    induction S using Finset.induction_on with
    | empty => simp [fill]
    | @insert i S hi ih =>
      have t : fill (insert i S) = Function.update (fill S) i (w i) := by
        funext j
        by_cases e : j=i
        · subst j;simp [fill]
        simp [fill,e]
      rw [t,p,ih]
  simpa [fill] using h univ

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
  {F : I → Slot B} {k : ℕ} {G : Ambient B → Tensor I}

omit [Fintype I] in
theorem partValue (A : Tensor I) (i : I) (x y : Bits I) :
    part A i x y (x i) (y i) = A x y := by simp [part]

theorem partScalar (A : Tensor I) (p : ∀ i x y, ∃ c : ℂ, part A i x y = c • (1:R2)) :
    A = A 0 0 • (1:Tensor I) := by
  have d (x : Bits I) (i : I) (v : Fin 2) :
      A (Function.update x i v) (Function.update x i v) = A x x := by
    obtain ⟨c,h⟩ := p i x x
    change part A i x x v v = _
    rw [←partValue A i x x,h]
    simp
  ext x y
  by_cases e : x=y
  · subst y
    simpa using allChanges (fun a => A a a) d (0:Bits I) x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  obtain ⟨c,h⟩ := p i x y
  rw [←partValue A i x y,h]
  simp [Matrix.one_apply_ne e,Matrix.one_apply_ne hi]

namespace Commutes
variable (p : Commutes F k G) (s : ∀ i, Splits F i) (hk : 0<k)
include p s hk

theorem scalarPoint (z : Ambient B) : G z = G z 0 0 • (1:Tensor I) :=
  partScalar _ fun i x y => slice (s i) p hk z x y

theorem periodic (z : Ambient B) (a : Lattice B) :
    G (z+embed (k • a)) = G z := by
  have t := p.law a z
  conv_rhs at t =>
    rw [p.scalarPoint s hk z,mul_smul_comm,mul_one]
  have e : G z * transition F (k • a) z =
      G z 0 0 • transition F (k • a) z := by
    conv_lhs => rw [p.scalarPoint s hk z,smul_mul_assoc,one_mul]
  rw [←e] at t
  let T := transition F (k • a) z
  let W := transition F (-(k • a)) (z+embed (k • a))
  have r : T*W=1 := mul_eq_one_comm.mp (inverse F (k • a) z)
  have q := congrArg (fun M => M*W) t
  change G (z+embed (k • a))*T*W = G z*T*W at q
  rwa [mul_assoc,mul_assoc,r,mul_one,mul_one] at q

end Commutes
end
end KSOuter