import RayMatricesSpecial
import Signals421Values

/-! The seven sites may appear in any order consistent with the three
finite residues. This simply permutes the seven labels and three fold rows. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

def scaleIndex (k : K) : Fin 3 := if k = 70 then 0 else if k = 137 then 1 else 2
def posIndex (a : K) : Fin 3 := if a = 281 then 0 else if a = 97 then 1 else 2
def pairSlot421 (a b : Fin 3) : Fin 7 :=
  if a.val+b.val = 1 then 0 else if a.val+b.val = 2 then 1 else 2

def slotOf421 (f : Fin 3 → Fin 3) : Site → Fin 7
  | .inl (.inl j) => pairSlot421 (f (MF25.FinitePair.left j)) (f (MF25.FinitePair.right j))
  | .inl (.inr _) => 3
  | .inr j => mixedSlot421 (f j)

def slotMap (u : Fin 3 → K) : Site → Fin 7 := slotOf421 (posIndex ∘ u)

def tableInverse (k : K) (u : Fin 3 → K) : Matrices39 :=
  fun i => C (scaleIndex k) (slotMap u i)

structure Matches421 (k : K) (u : Fin 3 → K) : Prop where
  model : ∀ i, B (scaleIndex k) (slotMap u i) = model421 k u i
  shape : ∀ i, d (scaleIndex k) (slotMap u i) = observer421 k u i
  cubic_model : ∀ j, p (scaleIndex k) (slotMap u (mixed j)) =
    cubeModel421 k u (tableInverse k u) j
  cubic_shape : ∀ j, q (scaleIndex k) (slotMap u (mixed j)) =
    cubeShape421 k u (tableInverse k u) j

theorem posIndex_inj {x y : K} (hx : x ∈ residues) (hy : y ∈ residues)
    (he : posIndex x = posIndex y) : x = y := by
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | rfl | exfalso; revert he; decide +kernel

theorem slot_inj_aux (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Function.Injective (slotOf421 ![a,b,c]) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact (ab rfl).elim | exact (ac rfl).elim | exact (bc rfl).elim | decide +kernel

variable {z : Roots} {k : K} {u : Fin 3 → K}

theorem Reduced.permutes (h : Reduced z k u) : Function.Injective (posIndex ∘ u) :=
  fun i j he => h.distinct (posIndex_inj (h.vals i).1 (h.vals j).1 he)

theorem Reduced.injective_slots (h : Reduced z k u) : Function.Injective (slotMap u) := by
  let f := posIndex ∘ u
  have hf : f = ![f 0,f 1,f 2] := by funext i; fin_cases i <;> rfl
  change Function.Injective (slotOf421 f)
  rw [hf]
  exact slot_inj_aux _ _ _ (h.permutes.ne (by decide : (0:Fin 3) ≠ 1))
    (h.permutes.ne (by decide : (0:Fin 3) ≠ 2)) (h.permutes.ne (by decide : (1:Fin 3) ≠ 2))

#print axioms posIndex_inj
#print axioms Reduced.injective_slots
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
