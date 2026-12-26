import FourNormalizedOutput
open Polynomial SignBudget
namespace MF01.FourBoundary
noncomputable section
abbrev OutData := (Fin 6 → ℝ) × Free4 × Four
-- H entries 0,1,2,4,5,6 stored in order; R entries 0,1,2,4.

def expansion (d : OutData) : ℕ → ℝ :=
  let h : Fin 7 → ℝ := ![d.1 0,d.1 1,d.1 2,0,d.1 3,d.1 4,d.1 5]
  let r : Fin 5 → ℝ := ![d.2.1 0,d.2.1 1,d.2.1 2,0,d.2.1 3]
  let α := d.2.2.1
  let v := d.2.2.2.1
  let w := d.2.2.2.2.1
  let z := d.2.2.2.2.2
  let c := α+h 6*h 5/2
  fun
  | 0 => h 0^2+r 0
  | 1 => 2*h 0*h 1+r 1
  | 2 => 2*h 0*h 2+h 1^2+r 2
  | 3 => 2*h 0*c+2*h 1*h 2+z+(h 6*w+h 5*v)/2
  | 4 => 2*h 0*h 4+2*h 1*c+h 2^2+r 4
  | 5 => 2*h 0*h 5+2*h 1*h 4+2*h 2*c+w
  | 6 => 2*h 0*h 6+2*h 1*h 5+2*h 2*h 4+c^2+v
  | 7 => 2*h 1*h 6+2*h 2*h 5+2*c*h 4
  | 8 => 2*h 0+2*h 6*h 2+2*h 5*c+h 4^2
  | 9 => 2*h 1+2*h 6*c+2*h 5*h 4
  | 10 => 2*h 2+2*h 6*h 4+h 5^2
  | 11 => 2*c+2*h 6*h 5
  | 12 => 2*h 4+h 6^2
  | 13 => 2*h 5
  | 14 => 2*h 6
  | 15 => 0
  | 16 => 1
  | _ => 0

def outputDecode (b : ℕ → ℝ) : OutData :=
  let h6 := b 14/2
  let h5 := b 13/2
  let h4 := (b 12-h6^2)/2
  let c := (b 11-2*h6*h5)/2
  let h2 := (b 10-2*h6*h4-h5^2)/2
  let h1 := (b 9-2*h6*c-2*h5*h4)/2
  let h0 := (b 8-2*h6*h2-2*h5*c-h4^2)/2
  let r0 := b 0-h0^2
  let r1 := b 1-2*h0*h1
  let r2 := b 2-2*h0*h2-h1^2
  let r4 := b 4-2*h0*h4-2*h1*c-h2^2
  let α := c-h6*h5/2
  let v := b 6-2*h0*h6-2*h1*h5-2*h2*h4-c^2
  let w := b 5-2*h0*h5-2*h1*h4-2*h2*c
  let z := b 3-2*h0*c-2*h1*h2-(h6*w+h5*v)/2
  (![h0,h1,h2,h4,h5,h6],(![r0,r1,r2,r4],(α,v,w,z)))

theorem decode_expansion (d : OutData) : outputDecode (expansion d)=d := by
  rcases d with ⟨h,r,a,v,w,z⟩
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [outputDecode,expansion] <;> ring
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [outputDecode,expansion] <;> ring
  apply Prod.ext
  · simp [outputDecode,expansion]
  apply Prod.ext
  · simp [outputDecode,expansion]; ring
  apply Prod.ext
  · simp [outputDecode,expansion]; ring
  · simp [outputDecode,expansion]; ring

#print axioms decode_expansion
end
end MF01.FourBoundary
