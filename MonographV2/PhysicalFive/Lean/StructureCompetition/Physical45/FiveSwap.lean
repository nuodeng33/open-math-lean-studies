module
public import StructureCompetition.Physical45.FiveReductionDual
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open RawPolynomial Marks45 Transition45
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
theorem raw_swap {A:Type*} [CommRing A] (w:Fin 11→A)(l r:Fin 13→A)(p q h t:A)(n:ℕ):
 main w r l q p h t n=main w l r p q h t n:=by
 dsimp only [main]
 congr 1
 · unfold con
   apply Finset.sum_congr rfl
   intro i hi
   unfold tr
   split_ifs <;> ring
 · ring
def switchInput : Input→Input
 | .shared i => .shared i | .left i => .right i | .right i => .left i
 | .p => .q | .q => .p | .half => .half | .target => .target
theorem switch_switch (j:Input):switchInput (switchInput j)=j:=by cases j <;> rfl
theorem switched_seed (a b c:K) (i:Fin 39)(j v:Input):
 seed (residueInputs a c b i) (switchInput j) v =
 seed (residueInputs a b c i) j (switchInput v):=by
 have hx:residueInputs a c b i v=residueInputs a b c i (switchInput v):=by cases v <;> rfl
 have ht :v=switchInput j ↔ switchInput v=j:=⟨fun e=>e ▸ switch_switch j,fun e=>by rw [←e,switch_switch]⟩
 unfold seed
 rw [hx]
 by_cases hv:v=switchInput j
 · rw [ite_eq_left hv,ite_eq_left (ht.mp hv)]
 · rw [ite_eq_right hv,ite_eq_right (mt ht.mpr hv)]
theorem switched_dual (a b c:K) (i:Fin 39)(j:Input)(n:ℕ):
 dualRow (residueInputs a c b i) (switchInput j) n=dualRow (residueInputs a b c i) j n:=by
 unfold dualRow
 simp_rw [switched_seed]
 exact raw_swap _ _ _ _ _ _ _ _
def swappedColumn :Fin 39→Fin 39:=![0,1,2,3,4,5,6,7,8,9,10,24,25,26,27,28,29,30,31,32,33,34,35,36,11,12,13,14,15,16,17,18,19,20,21,22,23,38,37]
theorem swapped_involutive (j:Fin 39):swappedColumn (swappedColumn j)=j:=by fin_cases j <;> decide +kernel
def swappedEquiv : Equiv.Perm (Fin 39):=⟨swappedColumn,swappedColumn,swapped_involutive,swapped_involutive⟩
theorem swapped_input (j:Fin 39):colInput (swappedColumn j)=switchInput (colInput j):=by fin_cases j <;> decide +kernel
theorem swapped_jacobian (a b c:K):
 Jmod a b c=(Jmod a c b).submatrix id swappedEquiv:=by
 apply Matrix.ext
 intro i j
 change Jmod a b c i j = Jmod a c b i (swappedColumn j)
 rw [←jacobian_entry,←jacobian_entry,swapped_input,switched_dual]
theorem rank_of_swapped {a b c:K} (h:(Jmod a c b).det≠0):(Jmod a b c).det≠0:=by
 rw [swapped_jacobian a b c,Matrix.det_permute']
 exact mul_ne_zero ((Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign swappedEquiv)).ne_zero) h
#print axioms rank_of_swapped
end
end StructureCompetition.Physical45.Radial.FiveReduction
