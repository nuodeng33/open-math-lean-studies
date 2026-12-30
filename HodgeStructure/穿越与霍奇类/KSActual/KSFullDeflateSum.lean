import KSFullDeflateBar

namespace KSDeflate
open KSRegular KSDown KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSPlane (Δ shift)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}

open KSLane (total product start endAt totalAt productAt startAt endValue)
open Finsupp (single single_add single_sub)
variable {I : Type} {D : V → I → M →+ M} {E : V → I → N →+ N}
    (r : ∀ i, Retract (simple M) A (fun z => D z i) (simple N) B (fun z => E z i))

def summed : Retract (simple (I →₀ M)) (KSLevel.total (fun _ => A))
    (fun z => total (D z)) (simple (I →₀ N)) (KSLevel.total (fun _ => B))
    (fun z => total (E z)) where
  π := start id (fun i => (r i).π)
  ι := start id (fun i => (r i).ι)
  H := start id (fun i => (r i).H)
  forward :=
    ⟨KSRegular.start id (F:=fun i _ => (r i).π) (fun i => (r i).forward.regular),
      fun z => KSLevel.start id (fun i => (r i).forward.graded z)⟩
  backward :=
    ⟨KSRegular.start id (F:=fun i _ => (r i).ι) (fun i => (r i).backward.regular),
      fun z => KSLevel.start id (fun i => (r i).backward.graded z)⟩
  homotopy :=
    ⟨KSRegular.start id (F:=fun i _ => (r i).H) (fun i => (r i).homotopy.regular),
      fun z => KSLevel.start id (fun i => (r i).homotopy.graded z)⟩
  split := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y e t => rw [map_add,map_add,e,t]
    | single i x => simp only [startAt,id_eq,(r i).split]
  pro := by
    intro z x
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y e t => simp only [map_add,e,t]
    | single i x => simp only [totalAt,startAt,id_eq,(r i).pro]
  sec := by
    intro z x
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y e t => simp only [map_add,e,t]
    | single i x => simp only [totalAt,startAt,id_eq,(r i).sec]
  cone := by
    intro z x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y e t =>
      simp only [map_add]
      rw [add_add_add_comm,e,t]
      abel
    | single i x =>
      simp only [totalAt,startAt,id_eq,←single_add,←single_sub,(r i).cone]

end
end KSDeflate