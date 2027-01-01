import MiddleReturnDual

namespace MiddleReturn

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

inductive Model (A : Module.End K V) : Prop where
  | scalar (D : K) (hD : D ≠ 0) (act : ∀ x, A x = D • x)
  | pairing (D : K) (hD : 0 < D) (b : V →ₗ[K] V →ₗ[K] K)
      (sep : ∀ x, (∀ y, b x y = 0) → x = 0)
      (act : ∀ x y, b (A x) y = D * b x y)
  | rank_one (D : K) (hD : 0 < D) (l : V →ₗ[K] K) (e : V)
      (pos : 0 ≤ l e) (act : ∀ x, A x = D • x + l x • e)
  | transpose {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (B : Module.End K W) (g : V →ₗ[K] W →ₗ[K] K)
      (hs : ∀ x y, g (A x) y = g x (B y))
      (sep : ∀ x, (∀ y, g x y = 0) → x = 0)
      (D : K) (hD : 0 < D) (l : W →ₗ[K] K) (e : W)
      (pos : 0 ≤ l e) (act : ∀ y, B y = D • y + l y • e)
  | surface (D u : K) (hD : 0 < D) (hu : 0 ≤ u)
      (q b : V →ₗ[K] V →ₗ[K] K) (l f : V →ₗ[K] K) (h : V)
      (hl : 0 < l h) (hf : 0 ≤ f h) (hh : 0 < q h h)
      (neg : ∀ v, l v = 0 → v ≠ 0 → q v v < 0)
      (sym : ∀ x y, b x y = b y x)
      (act : ∀ x y, q (A x) y = b x y)
      (form : ∀ v, b v v = D * q v v + l v * f v + l v * f v + u * l v * l v)

end MiddleReturn
