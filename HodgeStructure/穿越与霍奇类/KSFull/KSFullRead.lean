import KSFullOdd
namespace KSFull
open NineTable Finset



def add3 (f : (W → Vec4) → ℤ) : List Affine → ℤ
  | [a,b,c] => f (byChannel (low3 a b c) svY)
  | _ => 0

def add5 (f : (W → Vec4) → ℤ) : List Affine → ℤ
  | [a,b,c,d,e] => f (byChannel (low5 a b c d e) sv)
  | _ => 0

def add4 (f : Q4 → Q4 → ℤ) : List Affine → ℤ
  | [a,b,c,d] => f (arr a.t b.t c.t d.t) (arr a.x b.x c.x d.x)
  | _ => 0

def raw0 (u : List Affine) := (-8)^4 * add4 (fun A _ => A.det^4) u
def raw2 (u : List Affine) (a b : W) := (-8)^4 * add4 (fun A X0 => d2 A X0 a b) u
def raw4 (u : List Affine) (a b c d : W) :=
  (-8)^5 * add5 (fun h => fourLinear h a b c d) u +
  (-8)^3 * add3 (fun h => fourLinear h a b c d) u +
  (-8)^4 * add4 (fun A X0 => d4 A X0 a b c d) u

def on {α : Type} (t : Option α) (f : α → ℤ) : ℤ :=
   (t.map f).getD 0

theorem r3 (u : List Affine) (a b c d : W) :
    add3 (fun h => fourLinear h a b c d) u =
        on (read3 u) (fun v => 4^4 * vol v a.2 b.2 c.2 d.2) := by
  unfold read3 add3
  split
  · simp only [on, Option.map_some, Option.getD_some,fourLinear,byY,detArr,flipY,vol]
  · split
    · grind
    · rfl

theorem r5 (u : List Affine) (a b c d : W) :
    add5 (fun h => fourLinear h a b c d) u =
        on (read5 u) (fun v => vol v a.1 b.1 c.1 d.1) := by
  unfold read5 add5
  split
  · simp only [on, Option.map_some, Option.getD_some,fourLinear,byX,detArr,vol]
  · split
    · grind
    · rfl

theorem r4 (f : Q4 → Q4 → ℤ) (g : Mixed → ℤ)
    (he : ∀ A X0, f A X0 = g ⟨A.det, K A X0⟩)
    (hz : ∀ q, g ⟨0,q⟩ = 0) (u : List Affine) :
    add4 f u = on (read4 u) g := by
  unfold read4 add4
  split
  · simp only [he,measuredMix,detArr]
    split
    · rename_i z0
      simp [z0,hz,on]
    · rfl
  · split
    · grind
    · rfl

theorem sumOn {α : Type} (u : List (List Affine))
    (f : List Affine → Option α) (g : α → ℤ) :
    (u.map (fun t => on (f t) g)).sum = ((u.filterMap f).map g).sum := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    cases e : f z <;> simp [on,e] at ih ⊢ <;> exact ih


end KSFull
