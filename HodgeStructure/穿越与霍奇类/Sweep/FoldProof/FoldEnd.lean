import FoldCorrect

/-!
End points of the algebraic argument. Products indexed by nonconstant
words may have signs. Only their paired weights must be invariant.
-/

namespace FoldEnd
open FoldCorrect

variable {I J R K F A B D T G : Type*} [Fintype I] [Fintype J] [Fintype F]
    [CommRing R] [CommRing K] [Fintype D] [DecidableEq D]
    [Fintype T] [Fintype B] {p : ℕ}

structure Panel (I J R K F A T : Type*) [Fintype I] [Fintype J]
    [CommRing R] [CommRing K] [Fintype F] (p : ℕ) where
  data : A → F → Datum I J R K
  restrict : A → T → F → R
  power : A → T → K
  reduce : K →+ ZMod p
  localize : ∀ x u, power x u =
    ∑ f, (data x f).integrate
      ((data x f).S (restrict x u f) * (data x f).numerator)

def cy (a : Panel I J R K F A T p) (x : A) (u : T) : ZMod p :=
  a.reduce (∑ f, (a.data x f).integrate
      (a.restrict x u f * correction (a.data x f)))

omit [Fintype T] in
theorem coefficient (a : Panel I J R K F A T p) (x : A) (u : T) :
    a.reduce (a.power x u) = cy a x u :=
  congrArg a.reduce (extract (a.data x) (a.restrict x) (a.power x) (a.localize x) u)

variable [Fact p.Prime] [Group G] [Fintype G] [DecidableEq G]

theorem prime (gp : IsPGroup p G)
    (a : A → (G → T) → ZMod p) (b : B → (G → T) → ZMod p)
    (f : Panel I J R K F A T p) (g : Panel I J R K F B T p)
    (inv : ∀ x y h u, a x (FoldPrime.shift h u) * b y (FoldPrime.shift h u) =
                        a x u * b y u)
    (ha : ∀ x u, a x (fun _ => u) = f.reduce (f.power x u))
    (hb : ∀ y u, b y (fun _ => u) = g.reduce (g.power y u))
    (m : Matrix A B ℤ)
    (read : ∀ x y, (m x y : ZMod p) = ∑ i, cy f x i * cy g y i)
    (r : D → A) (s : D → B)
    (h : (Matrix.of (fun x y => ∑ u, a (r x) u * b (s y) u)).det ≠ 0)
    {k : ℕ} (l : Matrix A (Fin k) ℚ) (w : Matrix (Fin k) B ℚ)
    (eq : m.map (fun x => (x : ℚ)) = l*w) : Fintype.card D ≤ k := by
  refine FoldRank.prime gp a b inv m ?_ r s h l w eq
  intro x y
  rw [read]
  exact Finset.sum_congr rfl fun i _ => by rw [ha,hb,coefficient,coefficient]

theorem involution
    (a : A → T → T → ZMod 2) (b : B → T → T → ZMod 2)
    (f : Panel I J R K F A T 2) (g : Panel I J R K F B T 2)
    (sa : ∀ x i j, a x i j = a x j i)
    (sb : ∀ y i j, b y i j = b y j i)
    (ha : ∀ x u, a x u u = f.reduce (f.power x u))
    (hb : ∀ y u, b y u u = g.reduce (g.power y u))
    (m : Matrix A B ℤ)
    (read : ∀ x y, (m x y : ZMod 2) = ∑ i, cy f x i * cy g y i)
    (r : D → A) (s : D → B)
    (h : (Matrix.of (fun x y => ∑ i, ∑ j, a (r x) i j * b (s y) i j)).det ≠ 0)
    {k : ℕ} (l : Matrix A (Fin k) ℚ) (w : Matrix (Fin k) B ℚ)
    (eq : m.map (fun x => (x : ℚ)) = l*w) : Fintype.card D ≤ k := by
  refine FoldRank.two a b sa sb m ?_ r s h l w eq
  intro x y
  rw [read]
  exact Finset.sum_congr rfl fun i _ => by rw [ha,hb,coefficient,coefficient]

end FoldEnd
