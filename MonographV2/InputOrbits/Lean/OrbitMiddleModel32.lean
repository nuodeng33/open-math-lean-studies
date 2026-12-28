import OrbitMiddle

namespace MF25.FullOrbit.Degree32
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

variable {R S : Type} [CommRing R] [CommRing S]

def baseU (z : R) : R := z^16 + z^12
def baseV (z : R) : R := z^16 - z^12 + z^8 - z^4 + 1
def baseD (z : R) : R := -z^12
def armU (z : R) (i : Fin 33) : R :=
  if i.val = 14 then z else
  if i.val = 15 then z^13 else
  if i.val = 22 then z^2 else
  if i.val = 23 then z^10 else
  if i.val = 30 then z^3 else
  if i.val = 31 then z^15 else
  0

def armV (z : R) (i : Fin 33) : R :=
  if i.val = 5 then z^4 else
  if i.val = 6 then z^8 else
  if i.val = 7 then z^12 else
  if i.val = 11 then z else
  if i.val = 12 then z^5 else
  if i.val = 13 then z^13 else
  if i.val = 19 then z^2 else
  if i.val = 20 then z^10 else
  if i.val = 21 then z^14 else
  if i.val = 27 then z^3 else
  if i.val = 28 then z^7 else
  if i.val = 29 then z^15 else
  if i.val = 32 then z^16 else
  0

def armD (z : R) (i : Fin 33) : R :=
  if i.val = 0 then 1 else
  if i.val = 1 then z^4 else
  if i.val = 2 then z^8 else
  if i.val = 3 then z^12 else
  if i.val = 4 then z^16 else
  if i.val = 8 then z else
  if i.val = 9 then z^5 else
  if i.val = 10 then z^13 else
  if i.val = 16 then z^2 else
  if i.val = 17 then z^10 else
  if i.val = 18 then z^14 else
  if i.val = 24 then z^3 else
  if i.val = 25 then z^7 else
  if i.val = 26 then z^15 else
  0

def pack (z : R) : Recipe 33 R :=
  ⟨baseU z,baseV z,baseD z,0,0,armU z,armV z,armD z,fun _ => 0,fun _ => 0⟩

def slope (z : R) := 32 * z^31

theorem natural (φ : R →+* S) (z : R) : (pack z).map φ = pack (φ z) := by
  apply Recipe.ext
  all_goals try funext i
  all_goals simp [Recipe.map,pack,baseU,baseV,baseD,armU,armV,armD,apply_ite (⇑φ)]

theorem slope_map (φ : R →+* S) (z : R) : φ (slope z) = slope (φ z) := by
  simp [slope,map_ofNat]

theorem power : (pack (X : ℝ[X])).mean = X^32 := by
  unfold Recipe.mean
  simp only [pack,baseU,baseV,baseD]
  ring

theorem power_derivative : derivative (pack (X : ℝ[X])).mean = slope X := by
  rw [power]
  norm_num [slope,derivative_pow,map_ofNat]

def integers : Square 33 ℤ := fun i j =>
  (pack (i.val : ℤ)).middle 31 false (slope (i.val:ℤ)) j

def residues : Square 33 K := fun i j =>
  (pack (i.val : K)).middle 31 false (slope (i.val:K)) j

theorem real_entry (i j : Fin 33) : (integers i j : ℝ) =
    ((pack X).middle 31 false (slope X) j).eval (i.val:ℝ) := by
  unfold integers
  change Int.castRingHom ℝ _ = evalRingHom (i.val:ℝ) _
  rw [Recipe.middle_map,Recipe.middle_map,natural,natural,slope_map,slope_map]
  simp

theorem finite_entry (i j : Fin 33) : (integers i j : K) = residues i j := by
  unfold integers residues
  change Int.castRingHom K _ = _
  rw [Recipe.middle_map,natural,slope_map]
  simp

#print axioms power
#print axioms power_derivative
#print axioms real_entry
#print axioms finite_entry
end
end MF25.FullOrbit.Degree32
