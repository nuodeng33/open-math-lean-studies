module

public import StructureCompetition.PencilSelection.ConicMeasure

/-!
# Forty-five real coordinates for translated, scaled polar outputs

CUBIC-LINE.md §1. Follow the zero-based ordering: eight
prefix entries, sixteen polar entries, the coefficient b,
three consecutive blocks of six old coordinates, then the
overall multiplier and the shift of the input.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev Parameters44 := Fin 45 → ℝ

def fourSlots (P : Prefix) (a b c d : ℝ) : ℝ[X] :=
  C a*P.H+C b*X^4+C c*X^2+C d*X

def oldSlots (P : Prefix) (a b c d e f : ℝ) : ℝ[X] :=
  C a*P.T+fourSlots P b c d e+C f

def parameterPrefix (x : Parameters44) : Prefix :=
  ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7⟩

def parameterM (x : Parameters44) := fourSlots (parameterPrefix x) (x 8) (x 9) (x 10) (x 11)
def parameterR (x : Parameters44) := fourSlots (parameterPrefix x) 1 (x 12) (x 13) (x 14)
def parameterN (x : Parameters44) := fourSlots (parameterPrefix x) (x 15) (x 16) (x 17) (x 18)
def parameterK (x : Parameters44) := fourSlots (parameterPrefix x) (x 19) (x 20) (x 21) (x 22)

def parameterA (x : Parameters44) := polarA (parameterPrefix x)
  (parameterM x) (parameterN x) (parameterR x) (parameterK x) (x 23)

def parameterB (x : Parameters44) := polarB (parameterPrefix x)
  (parameterM x) (parameterN x) (parameterR x) (parameterK x)

def parameterU (x : Parameters44) :=
  oldSlots (parameterPrefix x) (x 25) (x 26) (x 27) (x 28) (x 29) (x 30)
def parameterV (x : Parameters44) :=
  oldSlots (parameterPrefix x) (x 31) (x 32) (x 33) (x 34) (x 35) (x 36)
def parameterW (x : Parameters44) :=
  oldSlots (parameterPrefix x) (x 37) (x 38) (x 39) (x 40) (x 41) (x 42)

def parameterF (x : Parameters44) := parameterA x+C (x 24)*parameterB x+parameterU x
def parameterG (x : Parameters44) := parameterB x+parameterV x

def parameterBase (x : Parameters44) := C (x 43)*(parameterF x*parameterG x)+parameterW x
def parameterOutput (x : Parameters44) := taylor (x 44) (parameterBase x)
def parameterPair (x : Parameters44) := packed (parameterF x) (parameterG x)

def Active44 (x : Parameters44) : Prop :=
  0 < x 23 ∧ x 43 ≠ 0 ∧ (parameterPrefix x).h ≠ 0 ∧
    Usable (upper (parameterPair x)) (lower (parameterPair x))

theorem fourSlots_mem (P : Prefix) (a b c d : ℝ) : fourSlots P a b c d ∈ slots P :=
  slots_iff.mpr ⟨a,b,c,d,rfl⟩

theorem oldSlots_mem (P : Prefix) (a b c d e f : ℝ) : oldSlots P a b c d e f ∈ P.V :=
  P.V.add_mem (P.V.add_mem (mul_C_mem _ (T_mem P))
    (U_le_V _ (slots_upper _ (fourSlots_mem ..)))) (constant_old _ _)

theorem oldSlots_exhaust {P : Prefix} {u : ℝ[X]} (hu : u ∈ P.V) :
    ∃ a b c d e f, oldSlots P a b c d e f = u := by
  obtain ⟨v,hv,a,rfl⟩ := mem_augment.mp hu
  have hm : v-C (v.coeff 0) ∈ slots P := by
    rw [slots_mem]
    exact ⟨P.U.sub_mem hv (by simpa using mul_C_mem (v.coeff 0) (early_le_U _ early_one)),
      by rw [coeff_sub,coeff_C_zero,sub_self]⟩
  obtain ⟨b,c,d,e,he⟩ := slots_iff.mp hm
  refine ⟨a,b,c,d,e,v.coeff 0,?_⟩
  rw [oldSlots,fourSlots,← he,smul_eq_C_mul]
  ring

theorem parameters_polar {x : Parameters44} (ht : 0 < x 23) :
    PolarPair (parameterPrefix x) (parameterF x) (parameterG x) := by
  have hr : (parameterR x).coeff 8 = 1 := by
    have he : (parameterPrefix x).H.coeff 8 = 1 := (parameterPrefix x).octBlock.2
    norm_num [parameterR,fourSlots,coeff_C_mul,coeff_X_pow,coeff_X,he]
  refine ⟨parameterM x,parameterN x,parameterR x,parameterK x,x 23,x 24,
    ⟨fourSlots_mem ..,fourSlots_mem ..,fourSlots_mem ..,hr,fourSlots_mem ..,ht⟩,?_,?_⟩
  · convert oldSlots_mem (parameterPrefix x) (x 25) (x 26) (x 27) (x 28) (x 29) (x 30) using 1
    unfold parameterF parameterA parameterB parameterU
    ring
  change parameterB x+parameterV x-parameterB x ∈ _
  rw [add_sub_cancel_left]
  exact oldSlots_mem (parameterPrefix x) (x 31) (x 32) (x 33) (x 34) (x 35) (x 36)

end
end StructureCompetition.PencilSelection
