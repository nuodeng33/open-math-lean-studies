import KSFullDegree

namespace KSKoszul
universe u v w

/-- The regularity assumptions are local. R, M, and both equations may
vary independently on each member of each level of a cover. -/
structure Chart where
  R : Type u
  ring : CommRing R
  M : Type v
  group : AddCommGroup M
  action : letI := ring; letI := group; Module R M
  f : R × R
  g : R × R
  regular : letI := ring; letI := group; letI := action; Sequence f g M

attribute [instance] Chart.ring Chart.group Chart.action

structure Atlas where
  I : ℕ → Type w
  loc : ∀ p, I p → Chart.{u,v}

namespace Atlas
variable (A : Atlas)

abbrev Row (p : ℕ) := ∀ i : A.I p, Both (A.loc p i).M
abbrev Total := ∀ p : ℕ, A.Row p

def vertical (p : ℕ) (x : A.Row p) : A.Row p := fun i =>
   product (A.loc p i).f (A.loc p i).g (x i)

def hom (n : ℕ) (x : A.Total) :=
   ∀ (p : ℕ) (i : A.I p) (j k : Fin 4), p + (wt j + wt k) ≠ n → x p i j k = 0

def above (p : ℕ) (x : A.Total) := ∀ q, q < p → x q = 0

def supported (x : A.Total) :=
    ∀ i, combined (A.loc 0 i).f (A.loc 0 i).g (x 0 i 3 3)

def one (p : ℕ) (b : A.Row p) : A.Total := fun q =>
   if h : p = q then h ▸ b else 0

theorem selfOne (p : ℕ) (b : A.Row p) : A.one p b p = b := by simp [one]

theorem otherOne (p q : ℕ) (b : A.Row p) (h : p ≠ q) : A.one p b q = 0 := by simp [one,h]

theorem aboveOne (p : ℕ) (b : A.Row p) : A.above p (A.one p b) :=
  fun q h => A.otherOne _ _ _ (by omega)

theorem oneHom (p n : ℕ) (b : A.Row p) (h : ∀ i, Pure n (b i)) :
    A.hom (p+n) (A.one p b) := by
  intro q
  by_cases eq : p = q
  · subst q
    rw [selfOne]
    intro i j k e
    exact (h i).vanish (by omega)
  rw [otherOne _ _ _ _ eq]
  exact fun _ _ _ _ => rfl

theorem rowHom {n : ℕ} {x : A.Total} (hx : A.hom n x) (p : ℕ) (hp : p ≤ n) (i : A.I p) :
    Pure (n-p) (x p i) := by
  funext j k
  simp only [part]
  split
  · rfl
  · exact (hx p i j k (by omega)).symm

theorem vanished {n : ℕ} {x : A.Total} (hx : A.hom n x)
    (p : ℕ) (hp : n < p) : x p = 0 := by
  funext i j k
  exact hx p i j k (by omega)

theorem homSub {n : ℕ} {x y : A.Total} (hx : A.hom n x) (hy : A.hom n y) :
    A.hom n (x-y) := by
  intro p i j k e
  simp only [Pi.sub_apply,hx p i j k e,hy p i j k e,sub_zero]

theorem homAdd {n : ℕ} {x y : A.Total} (hx : A.hom n x) (hy : A.hom n y) :
    A.hom n (x+y) := by
  intro p i j k e
  simp only [Pi.add_apply,hx p i j k e,hy p i j k e,add_zero]

theorem homZero (n : ℕ) : A.hom n 0 := fun _ _ _ _ _ => rfl

theorem initialVertical (p : ℕ) : A.vertical p 0 = 0 := by
  funext i j k
  fin_cases j <;> fin_cases k <;> simp [vertical,product,D]

end Atlas
end KSKoszul
