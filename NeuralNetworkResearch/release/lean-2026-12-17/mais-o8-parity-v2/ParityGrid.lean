import ParityEvent

/-! §5. A shorter certificate than the exhaustive sweep. Ties give
    a fraction with numerator ≤ 414. Gaps are Farey neighbors; on each
    retained interval both unsigned totals are decreasing separately. -/
namespace MAIS.CoinLine.Parity.DownCheck
abbrev Fr := ℕ × ℕ
def clipped (u b n : ℕ) :=
  let k := min n ((u+b-1)/b)
  k*(2*u - b*(k-1))

def row (s : Fr) (side : Bool) (c : ℕ) : ℕ :=
  let u := 414*s.2 - s.1*c
  if side then clipped u s.2 c else clipped (u - s.2*(c+1)) s.2 827

def total (s : Fr) (side : Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => total s side k + row s side (k+1)

def lo (s : Fr) := total s true 414
def hi (s : Fr) := total s false 414
def safe (l r : Fr) : Prop := hi l * r.2 < lo r * l.2 ∨ lo l * r.2 < hi r * l.2

def jump (l r : Fr) : Prop := r.1*l.2 = l.1*r.2 + 1 ∧ 414 < l.1 + r.1
def chkJump (s l : Fr) : Bool := decide (show Prop from (l.1*s.2 = s.1*l.2+1 ∧ 414 < s.1+l.1))
def chkSafe (l r : Fr) : Bool := decide (hi l * r.2 < lo r * l.2 ∨ lo l * r.2 < hi r * l.2)
def covers : Fr → List (Fr × Fr) → Bool
  | s, [] => chkJump s (412,1)
  | s, (l,r)::xs => decide (0 < l.2 ∧ 0 < r.2) && chkJump s l && chkSafe l r && covers r xs

def grid : List (Fr × Fr) := [
  ((414,413),(96,95)),
  ((383,379),(229,226)),
  ((305,301),(143,141)),
  ((357,352),(70,69)),
  ((349,344),(347,342)),
  ((208,205),(277,273)),
  ((346,341),(346,341)),
  ((69,68),(275,271)),
  ((206,203),(271,267)),
  ((203,200),(65,64)),
  ((389,383),(231,227)),
  ((404,397),(131,128)),
  ((349,341),(383,368)),
  ((51,49),(106,97)),
  ((365,334),(154,123)),
  ((303,242),(395,223)),
  ((62,35),(72,19)),
  ((379,100),(223,14)),
  ((239,15),(143,1)),
  ((287,2),(380,1)),
  ((381,1),(404,1)),
  ((405,1),(408,1)),
  ((409,1),(409,1)),
  ((410,1),(410,1)),
  ((411,1),(411,1))]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coverage : covers (1,1) grid := by
  decide +kernel

end MAIS.CoinLine.Parity.DownCheck
