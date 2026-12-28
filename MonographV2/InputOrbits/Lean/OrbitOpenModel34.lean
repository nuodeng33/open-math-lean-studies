import OrbitOpenFormal

namespace MF25.FullOrbit.Degree34
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

variable {R S : Type} [CommRing R] [CommRing S]

def baseU (z : R) : R := z^9 - 2*z^8 - 3*z^7 + z^6 + 2*z^4 - 3*z^2 + 3*z
def baseV (z : R) : R := z^8 + z^7 + z^6 + 3*z^4 - 3*z^2 - 3*z
def baseD (z : R) : R := 3*z^10 + z^9 + 2*z^8 + 4*z^7 + 2*z^6 - z^2 - z + 1
def baseE (z : R) : R := -z^10 - 3*z^9 - 2*z^8 - 2*z^6 - z^4 - 3*z^2 - 2*z
def baseW (z : R) : R := z^10 - z^9 - z^8 + z^7 - z^6 - z^4 - 3*z^2 + 3
def armU (z : R) (i : Fin 35) : R :=
  if i.val = 0 then z else
  if i.val = 1 then z^2 else
  if i.val = 2 then z^4 else
  if i.val = 3 then z^6 else
  if i.val = 4 then z^8 + z^7 else
  0

def armV (z : R) (i : Fin 35) : R :=
  if i.val = 5 then z else
  if i.val = 6 then z^2 else
  if i.val = 7 then z^4 else
  if i.val = 8 then z^6 else
  0

def armD (z : R) (i : Fin 35) : R :=
  if i.val = 9 then 1 else
  if i.val = 10 then z else
  if i.val = 11 then z^2 else
  if i.val = 12 then z^4 else
  if i.val = 13 then z^6 else
  if i.val = 14 then z^8 + z^7 else
  if i.val = 15 then z^9 - z^7 else
  if i.val = 16 then z^10 + z^7 else
  0

def armE (z : R) (i : Fin 35) : R :=
  if i.val = 17 then z else
  if i.val = 18 then z^2 else
  if i.val = 19 then z^4 else
  if i.val = 20 then z^6 else
  if i.val = 21 then z^8 + z^7 else
  if i.val = 22 then z^9 - z^7 else
  if i.val = 23 then z^10 + z^7 else
  0

def armW (z : R) (i : Fin 35) : R :=
  if i.val = 24 then 1 else
  if i.val = 25 then z else
  if i.val = 26 then z^2 else
  if i.val = 27 then z^4 else
  if i.val = 28 then z^6 else
  if i.val = 29 then z^8 + z^7 else
  if i.val = 30 then z^9 - z^7 else
  if i.val = 31 then z^10 + z^7 else
  0

def pack (z : R) : Recipe 35 R :=
  ⟨baseU z,baseV z,baseD z,baseE z,baseW z,armU z,armV z,armD z,armE z,armW z⟩

def slope (z : R) := 34*z^33 - 66*z^32 - 224*z^31 + 780*z^29 + 696*z^28 - 168*z^27 + 1404*z^26 + 3146*z^25 + 150*z^24 - 5352*z^23 - 4554*z^22 - 616*z^21 - 3024*z^20 - 5420*z^19 - 3724*z^18 + 7506*z^17 + 14348*z^16 + 1280*z^15 - 7020*z^14 - 952*z^13 + 6110*z^12 + 3420*z^11 - 4224*z^10 - 5480*z^9 - 279*z^8 + 2776*z^7 - 231*z^6 - 1314*z^5 - 80*z^4 + 432*z^3 + 24*z^2 - 52*z - 2

theorem natural (φ : R →+* S) (z : R) : (pack z).map φ = pack (φ z) := by
  apply Recipe.ext
  all_goals try funext i
  all_goals simp [Recipe.map,pack,baseU,baseV,baseD,baseE,baseW,armU,armV,armD,armE,armW,apply_ite (⇑φ),map_ofNat]

theorem slope_map (φ : R →+* S) (z : R) : φ (slope z) = slope (φ z) := by
  simp [slope,map_ofNat]

theorem value_derivative : derivative (pack (X : ℝ[X])).value = slope X := by
  norm_num [Recipe.value,Recipe.mean,pack,baseU,baseV,baseD,baseE,baseW,slope,derivative_mul,derivative_pow,map_ofNat]
  ring

def integers : Square 35 ℤ := fun i j =>
  (pack (i.val : ℤ)).column 33 32 34 true (i.val:ℤ) (slope (i.val:ℤ)) j

def residues : Square 35 K := fun i j =>
  (pack (i.val : K)).column 33 32 34 true (i.val:K) (slope (i.val:K)) j

theorem real_entry (i j : Fin 35) : (integers i j : ℝ) =
    ((pack X).column 33 32 34 true X (slope X) j).eval (i.val:ℝ) := by
  apply Recipe.eval_lift (t := pack (i.val : ℤ)) (d := slope (i.val : ℤ))
  · rw [natural,natural]
    simp
  · change evalRingHom (i.val:ℝ) (slope X) = Int.castRingHom ℝ (slope (i.val : ℤ))
    rw [slope_map,slope_map]
    simp

theorem finite_entry (i j : Fin 35) : (integers i j : K) = residues i j := by
  unfold integers residues
  change Int.castRingHom K _ = _
  rw [Recipe.column_map,natural,slope_map]
  simp

#print axioms value_derivative
#print axioms real_entry
#print axioms finite_entry
end
end MF25.FullOrbit.Degree34
