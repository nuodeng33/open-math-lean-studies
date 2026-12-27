import OrdinaryFirstReduction
import SevenShapeActual
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Marks45 Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four SevenActual
open MF25.FinitePair
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
def actualOrdinary (z : Roots) (i : Fin 3) :=
  SevenActual.chart z.x0 (finitePos z (left i)) (finitePos z (right i))
def labels : Site → Fin 4 × Fin 4
 | .inl (.inl j) => ((left j).succ,(right j).succ)
 | .inl (.inr _) => (0,0)
 | .inr j => (0,j.succ)
theorem labels_inj : Function.Injective labels := by decide
theorem labels_sorted (i:Site) : (labels i).1 ≤ (labels i).2 := by decide +revert
theorem labels_diff (i:Site) : (labels i).1 ≠ (labels i).2 ↔ i ≠ contactSite := by decide +revert
def decode (z:Roots) : Fin 4 → ℝ := Fin.cases 0 (finitePos z)
theorem finite_nonzero (z:Roots)(i:Fin 3):finitePos z i≠0 := by
 fin_cases i
 · change z.x1⁻¹ ≠ 0; exact inv_ne_zero (root_nonzero0 z)
 · change z.x2⁻¹ ≠ 0; exact inv_ne_zero (root_nonzero1 z)
 · change z.x3⁻¹ ≠ 0; exact inv_ne_zero (root_nonzero2 z)
theorem decode_inj (z:Roots):Function.Injective (decode z) := by
 intro a
 refine Fin.cases ?_ (fun ia=>?_) a
 · intro b
   refine Fin.cases ?_ (fun ib=>?_) b
   · intro; rfl
   · intro h; exact False.elim (finite_nonzero z ib h.symm)
 · intro b
   refine Fin.cases ?_ (fun ib=>?_) b
   · intro h; exact False.elim (finite_nonzero z ia h)
   · intro h; exact congrArg Fin.succ (finite_pos_distinct z h)
theorem unordered_decode (z:Roots)(a b c d:Fin 4)
 (hs:decode z a+decode z b=decode z c+decode z d)
 (hp:decode z a*decode z b=decode z c*decode z d):
 (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
 have e:(decode z a-decode z c)*(decode z a-decode z d)=0 := by
   linear_combination decode z a*hs-hp
 rcases mul_eq_zero.mp e with h|h
 · have h1:=sub_eq_zero.mp h
   exact Or.inl ⟨decode_inj z h1,decode_inj z (by linarith)⟩
 · have h1:=sub_eq_zero.mp h
   exact Or.inr ⟨decode_inj z h1,decode_inj z (by linarith)⟩
def sites (z:Roots)(i:Site):Marks45.Chart :=
 SevenActual.chart z.x0 (decode z (labels i).1) (decode z (labels i).2)
theorem sites_inj (z:Roots):Function.Injective (sites z) := by
 intro i j h
 have hs : decode z (labels i).1 + decode z (labels i).2 =
   decode z (labels j).1 + decode z (labels j).2 := congrArg (fun q:Marks45.Chart=>q.2.2.2.1) h
 have hp : decode z (labels i).1 * decode z (labels i).2 =
   decode z (labels j).1 * decode z (labels j).2 := congrArg (fun q:Marks45.Chart=>q.2.2.2.2) h
 apply labels_inj
 rcases unordered_decode z _ _ _ _ hs hp with h|h
 · exact Prod.ext h.1 h.2
 · have hi:=labels_sorted i
   have hj:=labels_sorted j
   have he:(labels i).1=(labels i).2:=by
     apply le_antisymm hi
     rw [h.1,h.2] at *; exact hj
   exact Prod.ext (he.trans h.2) (he.symm.trans h.1)
theorem sites_ordinary (z:Roots)(i:Fin 3):sites z (ordinary i)=actualOrdinary z i:=rfl
theorem sites_contact (z:Roots):sites z contactSite=SevenActual.chart z.x0 0 0:=rfl
theorem sites_mixed (z:Roots)(i:Fin 3):sites z (mixed i)=SevenActual.chart z.x0 0 (finitePos z i):=rfl
theorem decoded_listed (z:Roots)(r:AtRoot z)(i:Fin 4):SevenActual.listed z.x0 (decode z i) := by
 refine Fin.cases ?_ (fun j=>?_) i
 · exact Or.inl rfl
 · exact finite_listed z r j
theorem sites_distinct_arms (z:Roots)(i:Site)(hi:i≠contactSite):
 decode z (labels i).1≠decode z (labels i).2 :=
 (decode_inj z).ne ((labels_diff i).mpr hi)
theorem sites_shape (z:Roots)(r:AtRoot z)(i:Site):
 Marks45.shape 0 (sites z i)= ![-1,1,0,-1] := by
 apply SevenActual.physical_shape r.hy r.hp (decoded_listed z r _) (decoded_listed z r _)
 by_cases h:i=contactSite
 · subst i; exact Or.inr ⟨rfl,rfl⟩
 · exact Or.inl (sites_distinct_arms z i h)
theorem sites_strict (z:Roots)(r:AtRoot z)(i:Site)(hi:i≠contactSite):
 Strict (sites z i) := (SevenActual.all_guards r.hy _ _).2.2.mpr (sites_distinct_arms z i hi)
theorem sites_double (z:Roots)(r:AtRoot z):
 (sites z contactSite).2.2.2.1=0 ∧ (sites z contactSite).2.2.2.2=0 ∧
 pivot (sites z contactSite).1≠0 := by
 rw [sites_contact]
 exact ⟨add_zero _,mul_zero _,(SevenActual.all_guards r.hy 0 0).2.1⟩

theorem seven_physical_positions :
    ∃ z : Roots, AtRoot z ∧ Function.Injective (sites z) ∧
      (∀ i, i ≠ contactSite → Strict (sites z i)) ∧
      (∀ i, Marks45.shape 0 (sites z i) = ![-1,1,0,-1]) ∧
      (sites z contactSite).2.2.2.1 = 0 ∧ (sites z contactSite).2.2.2.2 = 0 ∧
        pivot (sites z contactSite).1 ≠ 0 := by
  obtain ⟨z,r⟩ := root_exists
  exact ⟨z,r,sites_inj z,sites_strict z r,sites_shape z r,sites_double z r⟩

#print axioms sites_inj
#print axioms sites_shape
#print axioms seven_physical_positions
end
end MF25.Crossing44.Reconstructed
