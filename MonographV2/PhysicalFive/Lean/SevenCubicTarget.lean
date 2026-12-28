import SevenShapeActual
import StructureCompetition.Physical45.PackedPure
import StructureCompetition.Physical45.PackedFirst
import StructureCompetition.Physical45.PackedSecond
import StructureCompetition.Physical45.PackedThird

/-! Coefficients in the X, X^12 packing of the four layers. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set
open Radial (arm target degreeAt trim convolution)
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 2700000

def qLayer (k n : ℝ) : ℕ → ℝ
  | 0 => -1
  | 1 => -1
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 12 => (-769/86)*k
  | 13 => (2981/516)*k
  | 14 => (-889/258)*k
  | 15 => (155/258)*k
  | 16 => (2/3)*k
  | 24 => (-769/86)*n + (-428696081/10176896)*k^2
  | 25 => (2981/516)*n + (6596951591/183184128)*k^2
  | 26 => (-889/258)*n + (-2195570761/91592064)*k^2
  | 27 => (155/258)*n + (814281965/91592064)*k^2
  | 28 => (2/3)*n
  | _ => 0

def sLayer (k n : ℝ) : ℕ → ℝ
  | 0 => 4
  | 1 => 3
  | 3 => -1
  | 5 => 1
  | 6 => 1
  | 12 => (29/12)*k
  | 13 => (869/258)*k
  | 14 => (953/516)*k
  | 15 => (407/258)*k
  | 16 => (-499/258)*k
  | 17 => (-2/3)*k
  | 24 => (29/12)*n + (79602215/4260096)*k^2
  | 25 => (869/258)*n + (387211765/91592064)*k^2
  | 26 => (953/516)*n + (51748235/20353792)*k^2
  | 27 => (407/258)*n + (762497903/91592064)*k^2
  | 28 => (-499/258)*n + (-85952709/10176896)*k^2
  | 29 => (-2/3)*n
  | _ => 0

def quintic (y : ℝ) (i : ℕ) : ℝ :=
  if i < 36 then qLayer (cubeScale y) (secondScale y) i
  else if i = 36 then solH0 y
  else if h : i ≤ 39 then intercept y ⟨i-37,by omega⟩ else 0

def sextic (y : ℝ) (i : ℕ) : ℝ :=
  if i < 36 then sLayer (cubeScale y) (secondScale y) i
  else quintic y i + if i = 36 then solH1 y
  else if h : i ≤ 40 then slope y ⟨i-37,by omega⟩ else 0

def cubicTarget (y : ℝ) : Cubic :=
  fun i => target (frame y) (sextic y) (quintic y) (i.val + 12*3)

theorem upper_nine (k n : ℝ) (u : Eleven) (f g : ℕ → ℝ)
    (a : f 6 = 1) (b : f 17 = (-2/3)*k) (c : f 29 = (-2/3)*n)
    (d : f 40 = 2 - (4/9)*(k*n)) (e : f 41 = 0)
    (p : g 5 = 1) (q : g 16 = (2/3)*k) (r : g 28 = (2/3)*n)
    (s : g 39 = 2 + (4/3)*(k*n)) (t : g 40 = 0) :
    target u f g (9+12*3) = 4 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,Radial.rowH,Radial.rowT]
  rw [a,b,c,d,e,p,q,r,s,t]
  ring

theorem target_last {y : ℝ} (hy : y ∈ Ioo lo hi) : cubicTarget y 9 = 4 := by
  apply upper_nine (cubeScale y) (secondScale y) (frame y) (sextic y) (quintic y)
    rfl rfl rfl _ _ rfl rfl rfl _ rfl
  · rw [(scale_properties hy).2.2]
    change 0 + (high y 1 (-1-y+tangentSlope y) 0 3 - high y 0 (-1-y) 0 3) = _
    norm_num [high,upperPositive]
    ring
  · change (0:ℝ)+0 = _
    exact add_zero _
  rw [(scale_properties hy).2.2]
  change high y 0 (-1-y) 0 2 = _
  norm_num [high,upperPositive]
  ring

#print axioms target_last
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
