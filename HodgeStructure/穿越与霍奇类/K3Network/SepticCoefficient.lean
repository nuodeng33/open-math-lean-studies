import Mathlib.Data.Int.Basic

/-! Coefficient extraction for the alternating product
   ∏ (xᵢ − xⱼ)(xᵢ + xⱼ)³.
   The recursion starts with the first variable. The exponent tuples are
   strictly decreasing. A repeated exponent has zero coefficient.
   The reduction from the intersection to this recursion is on paper. -/

namespace Septic

abbrev Term := ℤ × List ℕ

def insertSigned (v : ℕ) : List ℕ → Term
  | [] => (1, [v])
  | w :: rest =>
    if v = w then (0, [])
    else if v > w then (1, v :: w :: rest)
    else
      let (sign, out) := insertSigned v rest
      (-sign, w :: out)

def put (n bound tailPower : ℕ) (weight : ℤ) (s : List Term) : List Term :=
  if n < tailPower ∨ n > bound + tailPower then [] else
  s.filterMap fun (w, a) =>
    let (sign, b) := insertSigned (n - tailPower) a
    if sign = 0 then none else some (sign * w * weight, b)

def expand (bound : ℕ) : List ℕ → ℕ → List Term
  | [], m => if m = 0 then [(1, [])] else []
  | a :: tail, m =>
    if m > 4 * (tail.length + 1) then []
    else
      let part := fun (x y : ℕ) (w : ℤ) =>
        if m < x then [] else put a bound y w (expand bound tail (m-x))
      part 4 0 1 ++ part 3 1 2 ++ part 1 3 (-2) ++ part 0 4 (-1)

def coeff : ℕ → List ℕ → ℤ
  | 0, v => if v = [] then 1 else 0
  | _+1, [] => 0
  | n+1, a :: v =>
    (expand (4 * (n-1)) v a).foldl (fun total (w, tail) =>
      total + w * coeff n tail) 0

theorem threeCoeff : coeff 3 [5,4,3] = 2 := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
theorem sevenCoeff : coeff 7 [17,16,15,13,12,11,0] = 852 := by decide +kernel

theorem cubicDegree : 2^9 * coeff 3 [5,4,3] = 1024 := by
  rw [threeCoeff]
  decide

theorem septicDegree : 2^20 * coeff 7 [17,16,15,13,12,11,0] = 893386752 := by
  rw [sevenCoeff]
  decide

/-- Consequence of the two numerical bounds. The comparison with the
    geometric degrees requires the curve and incidence arguments. -/
theorem ratioBound (d : ℤ)
    (h : d ≤ 2^20 * coeff 7 [17,16,15,13,12,11,0]) : 1260260*d < 2^(30+20) := by
  rw [septicDegree] at h
  have e : (2 : ℤ)^(30+20) = 1125899906842624 := by decide
  rw [e]
  omega

end Septic
