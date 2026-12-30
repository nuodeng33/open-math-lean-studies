import KSFullRecodeSource

namespace KSRecode
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul (Box)
open KSShift (source columns)
open KSBlock (label index residual)
open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (transfer move mark)
open KSPlane (reset Lift)
variable {M N A B : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

open KSLane (out into total product outAt totalAt intoAt productAt)
open KSBlock (emits receives)
open KSArrow (slotAt)
variable (s t : Fin 6) (b c : Bool) (z : V)
  (u v : Γ → Word → Box (A →ₗ[ℂ] B))

def sides :=
  ∀ j, u (index b j) = (fun w => v (index c j) (transfer s t ∘ w)) ∧
    focused (v (index c j))

def summed (J : Type) := total (fun _ : J => switch (A:=M) s t)
def expanded (J : Type) := product (fun _ : J => switch (A:=M) s t)

theorem emitting (h : slotAt s b=slotAt t c) (g : sides s t b c u v) :
    (switch s t).comp (out (emits z b u)) =
      (out (emits (move s t z) c v)).comp (summed s t Period) := by
  apply Finsupp.addHom_ext
  intro i x
  rw [AddMonoidHom.comp_apply,outAt,AddMonoidHom.comp_apply,summed,totalAt,outAt,
    emits,emits,coordinate s t b c z h,(g i).1]
  exact DFunLike.congr_fun (pulled (KSImplement.outgoing (residual z b i)) s t
    (v (index c i)) (g i).2) x

theorem receiving (h : slotAt s b=slotAt t c) (g : sides s t b c u v) :
    (expanded s t Period).comp (into (receives z b u)) =
      (into (receives (move s t z) c v)).comp (switch s t) := by
  apply AddMonoidHom.ext
  intro x
  funext i
  rw [AddMonoidHom.comp_apply,expanded,productAt,intoAt,AddMonoidHom.comp_apply,
    intoAt,receives,receives,coordinate s t b c z h,(g i).1]
  exact DFunLike.congr_fun (pulled (KSImplement.incoming (residual z b i)) s t
    (v (index c i)) (g i).2) x

end
end KSRecode