/-!
Cleared denominators for the fixed-space subtraction. The three raw
intersection numbers are inputs here, independently computed in Python.
-/
namespace GaussianSeven

theorem mobius_one : (60:Nat)*384*4=92160 := by decide

theorem mobius_two : (30:Nat)*5*32*96=5*92160 := by decide

theorem mobius_coeff (a b : Nat)
    (ha : 92160*a=60*384*b) : 4*a=b := by
  omega

def projected (e s d den targetNum targetDen : Nat) :=
  targetDen * (96 * e + 5 * d) = 24 * s * targetDen + 96 * den * targetNum

theorem projection :
    projected 3246598277913991 (8*4930428179020773) (32*4145901784242933)
      131072 144325306125 64 := by rfl

theorem projected_degree :
    projected 15047416597130444800 1295579904353280 417941422080
      1 15047092723922138880 1 := by rfl

theorem residue : 144325306125%65537=(64*6963)%65537 := by decide

theorem exact_value (v : Nat)
    (hv : projected 3246598277913991 (8*4930428179020773) (32*4145901784242933)
      131072 v 64) :
    v=144325306125 ∧ 0<v ∧ v%65537=(64*6963)%65537 := by
  have h := projection
  have h0 := residue
  unfold projected at h hv
  omega

theorem level_change {R : Type} [Lean.Grind.CommRing R]
    (a b c : R) (h : a=c*b) : a * (c^3*c^3) = c^7*b := by
  rw [h]
  grind

end GaussianSeven
