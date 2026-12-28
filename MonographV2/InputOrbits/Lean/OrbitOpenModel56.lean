import OrbitOpenFormal

namespace MF25.FullOrbit.Degree56
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

variable {R S : Type} [CommRing R] [CommRing S]

def baseU (z : R) : R := z^14
def baseV (z : R) : R := z^14 + z^13 + z^7 + z
def baseD (_z : R) : R := 0
def baseE (z : R) : R := z^16 + z^5
def baseW (z : R) : R := z^12
def armU (z : R) (i : Fin 57) : R :=
  if i.val = 0 then z^2 else
  if i.val = 1 then z^4 else
  if i.val = 2 then z^5 else
  if i.val = 3 then z^7 else
  if i.val = 4 then z^10 else
  if i.val = 5 then z^12 else
  0

def armV (z : R) (i : Fin 57) : R :=
  if i.val = 6 then z^3 else
  if i.val = 7 then z^4 else
  if i.val = 8 then z^5 else
  if i.val = 9 then z^7 else
  if i.val = 10 then z^8 else
  if i.val = 11 then z^10 else
  if i.val = 12 then z^12 else
  if i.val = 13 then z^13 else
  0

def armD (z : R) (i : Fin 57) : R :=
  if i.val = 14 then 1 else
  if i.val = 15 then z else
  if i.val = 16 then z^2 else
  if i.val = 17 then z^3 else
  if i.val = 18 then z^4 else
  if i.val = 19 then z^5 else
  if i.val = 20 then z^7 else
  if i.val = 21 then z^8 else
  if i.val = 22 then z^10 else
  if i.val = 23 then z^12 else
  if i.val = 24 then z^13 else
  if i.val = 25 then z^14 else
  if i.val = 26 then z^15 else
  if i.val = 27 then z^16 else
  0

def armE (z : R) (i : Fin 57) : R :=
  if i.val = 28 then z else
  if i.val = 29 then z^2 else
  if i.val = 30 then z^3 else
  if i.val = 31 then z^4 else
  if i.val = 32 then z^5 else
  if i.val = 33 then z^7 else
  if i.val = 34 then z^8 else
  if i.val = 35 then z^10 else
  if i.val = 36 then z^12 else
  if i.val = 37 then z^13 else
  if i.val = 38 then z^14 else
  if i.val = 39 then z^15 else
  if i.val = 40 then z^16 else
  0

def armW (z : R) (i : Fin 57) : R :=
  if i.val = 41 then 1 else
  if i.val = 42 then z else
  if i.val = 43 then z^2 else
  if i.val = 44 then z^3 else
  if i.val = 45 then z^4 else
  if i.val = 46 then z^5 else
  if i.val = 47 then z^7 else
  if i.val = 48 then z^8 else
  if i.val = 49 then z^10 else
  if i.val = 50 then z^12 else
  if i.val = 51 then z^13 else
  if i.val = 52 then z^14 else
  if i.val = 53 then z^15 else
  if i.val = 54 then z^16 else
  0

def pack (z : R) : Recipe 57 R :=
  ⟨baseU z,baseV z,baseD z,baseE z,baseW z,armU z,armV z,armD z,armE z,armW z⟩

def slope (z : R) := 56*z^55 + 110*z^54 + 54*z^53 + 98*z^48 + 96*z^47 + 86*z^42 + 126*z^41 + 72*z^35 - 32*z^31 + 30*z^29 - 42*z^20 + 12*z^11 - 10*z^9

theorem natural (φ : R →+* S) (z : R) : (pack z).map φ = pack (φ z) := by
  apply Recipe.ext
  all_goals try funext i
  all_goals simp [Recipe.map,pack,baseU,baseV,baseD,baseE,baseW,armU,armV,armD,armE,armW,apply_ite (⇑φ)]

theorem slope_map (φ : R →+* S) (z : R) : φ (slope z) = slope (φ z) := by
  simp [slope,map_ofNat]

theorem value_derivative : derivative (pack (X : ℝ[X])).value = slope X := by
  norm_num [Recipe.value,Recipe.mean,pack,baseU,baseV,baseD,baseE,baseW,slope,derivative_mul,derivative_pow,map_ofNat]
  ring

def integers : Square 57 ℤ := fun i j =>
  (pack (i.val : ℤ)).column 55 55 56 false (i.val:ℤ) (slope (i.val:ℤ)) j

def residues : Square 57 K := fun i j =>
  (pack (i.val : K)).column 55 55 56 false (i.val:K) (slope (i.val:K)) j

theorem real_entry (i j : Fin 57) : (integers i j : ℝ) =
    ((pack X).column 55 55 56 false X (slope X) j).eval (i.val:ℝ) := by
  apply Recipe.eval_lift (t := pack (i.val : ℤ)) (d := slope (i.val : ℤ))
  · rw [natural,natural]
    simp
  · change evalRingHom (i.val:ℝ) (slope X) = Int.castRingHom ℝ (slope (i.val : ℤ))
    rw [slope_map,slope_map]
    simp

theorem finite_entry (i j : Fin 57) : (integers i j : K) = residues i j := by
  unfold integers residues
  change Int.castRingHom K _ = _
  rw [Recipe.column_map,natural,slope_map]
  simp

#print axioms value_derivative
#print axioms real_entry
#print axioms finite_entry
end
end MF25.FullOrbit.Degree56
