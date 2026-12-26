module

public import AScalar.Pivot

/-! MEAN-PAIR. Build the square16 wire by pivot extensions, including all thirty-five original coordinates. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


abbrev Two := ℝ × ℝ
abbrev Three := Two × ℝ
abbrev Four := Three × ℝ
abbrev Five := Four × ℝ
abbrev Six := Five × ℝ
abbrev Seven := Six × ℝ

def low2 : Pivot ℝ 2 :=
  ⟨inputs ℝ,first,X*X,by rw [←sq];exact .of_monic (monic_X_pow _) (natDegree_X_pow _),
    cap_input,by decide⟩

def low4 (x : Two) : Pivot Two 4 := low2.gate low2 x.2 x.1

def low8 (x : Two) (l r : Two) : Pivot Three 8 := (low4 x).gate (low4 x) r l

def low12 (x : Two) (l r u : Two) (v : Three) : Pivot Four 12 :=
  (low8 x l r).gate (low4 x) v u

def low16 (x : Two) (l r u : Two) (v : Three) (s : Two) (t : Four) : Pivot Five 16 :=
  (low12 x l r u v).gate (low4 x) t s

def low32 (x : Two) (l r u : Two) (v : Three) (s : Two) (t : Four) (i j : Five) :
    Pivot Six 32 :=
  let y := low16 x l r u v s t
  y.gate y j i

structure Wiring where
  x : Two
  l : Two
  r : Two
  u : Two
  v : Three
  s : Two
  t : Four
  i : Five
  j : Five
  off : ℝ
  out : Seven

def Wiring.head (x : Wiring) := low32 x.x x.l x.r x.u x.v x.s x.t x.i x.j

def Wiring.value (x : Wiring) := x.head.all.put (C x.off) x.out

lemma low2_grow : Grow 1 low2.rows := Grow.start.step entryX entryX

lemma low4_grow (x : Two) : Grow 2 (low4 x).rows :=
  (low2.via low2 le_rfl _ _).grow low2_grow

lemma low8_grow (x l r : Two) : Grow 3 (low8 x l r).rows :=
  ((low4 x).via (low4 x) le_rfl _ _).grow (low4_grow x)

lemma low12_via (x l r u : Two) (v : Three) :
    Via (low8 x l r).rows 8 4 (low12 x l r u v).rows :=
  (low8 x l r).via (low4 x) le_sup_left _ _

lemma low16_via (x l r u : Two) (v : Three) (s : Two) (t : Four) :
    Via (low12 x l r u v).rows 12 4 (low16 x l r u v s t).rows :=
  (low12 x l r u v).via (low4 x) (le_trans le_sup_left le_sup_left) _ _

theorem Wiring.path (x : Wiring) (h : x.value.natDegree = 32) : Path x.value := by
  let y := low16 x.x x.l x.r x.u x.v x.s x.t
  exact ⟨h,_,_,_,x.head.rows,low8_grow x.x x.l x.r,low12_via _ _ _ x.u x.v,
    low16_via _ _ _ _ _ x.s x.t,y.via y le_rfl x.j x.i,
    x.head.all.insert (const_mem x.head.all.one _) le_rfl x.out⟩

end
end MultiplicationBudget.AScalar
