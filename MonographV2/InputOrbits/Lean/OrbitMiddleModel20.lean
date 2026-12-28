import OrbitMiddle

namespace MF25.FullOrbit.Degree20
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

variable {R S : Type} [CommRing R] [CommRing S]

def baseU (z : R) : R := z^10 + 2*z^9 + 2*z^8 - 2*z^6 + 4*z^4 + z^3 - 8*z^2 - 33*z
def baseV (z : R) : R := z^10 - 2*z^9 + 2*z^8 - 2*z^6 + 4*z^4 - z^3 - 8*z^2 + 33*z
def baseD (z : R) : R := -84*z^10 - 48*z^8 + 65*z^6 - 130*z^4 + 1089*z^2
def armU (z : R) (i : Fin 21) : R :=
  if i.val = 14 then z else
  if i.val = 15 then z^2 else
  if i.val = 16 then z^6 - 2*z^4 else
  if i.val = 17 then z^8 else
  if i.val = 18 then z^9 else
  0

def armV (z : R) (i : Fin 21) : R :=
  if i.val = 8 then z else
  if i.val = 9 then z^2 else
  if i.val = 10 then z^3 else
  if i.val = 11 then z^6 - 2*z^4 else
  if i.val = 12 then z^8 else
  if i.val = 13 then z^9 else
  if i.val = 20 then z^10 else
  0

def armD (z : R) (i : Fin 21) : R :=
  if i.val = 0 then 1 else
  if i.val = 1 then z else
  if i.val = 2 then z^2 else
  if i.val = 3 then z^3 else
  if i.val = 4 then z^6 - 2*z^4 else
  if i.val = 5 then z^8 else
  if i.val = 6 then z^9 else
  if i.val = 7 then z^10 else
  0

def pack (z : R) : Recipe 21 R :=
  ⟨baseU z,baseV z,baseD z,0,0,armU z,armV z,armD z,fun _ => 0,fun _ => 0⟩

def slope (z : R) := 20 * z^19

theorem natural (φ : R →+* S) (z : R) : (pack z).map φ = pack (φ z) := by
  apply Recipe.ext
  all_goals try funext i
  all_goals simp [Recipe.map,pack,baseU,baseV,baseD,armU,armV,armD,apply_ite (⇑φ),map_ofNat]

theorem slope_map (φ : R →+* S) (z : R) : φ (slope z) = slope (φ z) := by
  simp [slope,map_ofNat]

theorem power : (pack (X : ℝ[X])).mean = X^20 := by
  unfold Recipe.mean
  simp only [pack,baseU,baseV,baseD]
  ring

theorem power_derivative : derivative (pack (X : ℝ[X])).mean = slope X := by
  rw [power]
  norm_num [slope,derivative_pow,map_ofNat]

def integers : Square 21 ℤ := fun i j =>
  (pack (i.val : ℤ)).middle 19 true (slope (i.val:ℤ)) j

def residues : Square 21 K := fun i j =>
  (pack (i.val : K)).middle 19 true (slope (i.val:K)) j

theorem real_entry (i j : Fin 21) : (integers i j : ℝ) =
    ((pack X).middle 19 true (slope X) j).eval (i.val:ℝ) := by
  unfold integers
  change Int.castRingHom ℝ _ = evalRingHom (i.val:ℝ) _
  rw [Recipe.middle_map,Recipe.middle_map,natural,natural,slope_map,slope_map]
  simp

theorem finite_entry (i j : Fin 21) : (integers i j : K) = residues i j := by
  unfold integers residues
  change Int.castRingHom K _ = _
  rw [Recipe.middle_map,natural,slope_map]
  simp

#print axioms power
#print axioms power_derivative
#print axioms real_entry
#print axioms finite_entry
end
end MF25.FullOrbit.Degree20
