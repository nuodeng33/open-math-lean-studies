import SevenResidueCenters

/-! The fixed order of the 39 physical coordinates and its specialization. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

def basis (j : Fin 39) : Marks45.Chart := Marks45.unpack (Pi.single j 1)

def basisK (j : Fin 39) : Input K :=
  (fun i => if i.val = j.val then 1 else 0,
   fun i => if 11 + i.val = j.val then 1 else 0,
   fun i => if 24 + i.val = j.val then 1 else 0,
   if j.val = 37 then 1 else 0, if j.val = 38 then 1 else 0)

def unflattenK (v : Fin 39 → K) : Input K :=
  (fun i => v ⟨i.val,by omega⟩,
   fun i => v ⟨11+i.val,by omega⟩,
   fun i => v ⟨24+i.val,by omega⟩,v 37,v 38)

theorem red_unflatten {v : Fin 39 → ℝ} {w : Fin 39 → K} (h : ∀ i, FRed (v i) (w i)) :
    RInput (Marks45.unpack v) (unflattenK w) :=
  ⟨fun i => h ⟨i.val,by omega⟩,fun i => h ⟨11+i.val,by omega⟩,
    fun i => h ⟨24+i.val,by omega⟩,h 37,h 38⟩

theorem red_basis (j : Fin 39) : RInput (basis j) (basisK j) := by
  have h (i : Fin 39) : FRed ((Pi.single j 1 : Fin 39 → ℝ) i) (if i.val = j.val then 1 else 0) := by
    by_cases e : i = j
    · subst i
      simpa using FRed.of_nat 1
    rw [Pi.single_eq_of_ne e,ite_eq_right (mt Fin.ext e)]
    simpa using FRed.of_nat 0
  have h' (i : Fin 39) : FRed ((Pi.single j 1 : Fin 39 → ℝ) i) (if j.val = i.val then 1 else 0) := by
    simpa only [eq_comm (a:=j.val) (b:=i.val)] using h i
  exact ⟨fun i => h ⟨i.val,by omega⟩,fun i => h ⟨11+i.val,by omega⟩,
    fun i => h ⟨24+i.val,by omega⟩,h' 37,h' 38⟩

#print axioms red_unflatten
#print axioms red_basis
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
