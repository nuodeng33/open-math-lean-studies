import KSFullDeflateSum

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

def expanded : Retract (each I M) (KSLevel.product (fun _ => A))
    (fun z => product (D z)) (each I N) (KSLevel.product (fun _ => B))
    (fun z => product (E z)) where
  π := endAt id (fun i => (r i).π)
  ι := endAt id (fun i => (r i).ι)
  H := endAt id (fun i => (r i).H)
  forward :=
    ⟨KSRegular.finish id (F:=fun i _ => (r i).π) (fun i => (r i).forward.regular),
      fun z => KSLevel.finish id (fun i => (r i).forward.graded z)⟩
  backward :=
    ⟨KSRegular.finish id (F:=fun i _ => (r i).ι) (fun i => (r i).backward.regular),
      fun z => KSLevel.finish id (fun i => (r i).backward.graded z)⟩
  homotopy :=
    ⟨KSRegular.finish id (F:=fun i _ => (r i).H) (fun i => (r i).homotopy.regular),
      fun z => KSLevel.finish id (fun i => (r i).homotopy.graded z)⟩
  split x := funext fun i => (r i).split (x i)
  pro z x := funext fun i => (r i).pro z (x i)
  sec z x := funext fun i => (r i).sec z (x i)
  cone z x := funext fun i => (r i).cone z (x i)

end
end KSDeflate