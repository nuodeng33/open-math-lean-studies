import KSFullActiveTransfer

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

variable (j : J)

def pull := (proj j).toAddMonoidHom
def one (x : R J × R J) := (proj j x.1,proj j x.2)

theorem pullD (u : R J × R J) (x : Box (R J)) :
    once (pull j) (D u x) = D (one j u) (once (pull j) x) :=
  onceD _ _ _ (map_mul (proj j) u.1) (map_mul (proj j) u.2) _

theorem pushD (u : R J × R J) (x : Box KSGerm.R) :
    once (push j) (D (one j u) x) = D u (once (push j) x) :=
  onceD _ _ _ (inter j u.1) (inter j u.2) _

theorem pullP (u v : R J × R J) (x : Both (R J)) :
    pairMap (pull j) (product u v x) =
      product (one j u) (one j v) (pairMap (pull j) x) :=
  twoD _ _ _ _ _ (map_mul (proj j) u.1) (map_mul (proj j) u.2)
    (map_mul (proj j) v.1) (map_mul (proj j) v.2) _

theorem pushP (u v : R J × R J) (x : Both KSGerm.R) :
    pairMap (push j) (product (one j u) (one j v) x) =
      product u v (pairMap (push j) x) :=
  twoD _ _ _ _ _ (inter j u.1) (inter j u.2) (inter j v.1) (inter j v.2) _

theorem round (x : Box (R J)) :
    once (push j) (once (pull j) x) = e {j} • x :=
  funext fun _ => KSUniform.left _ _

theorem pairRound (x : Both (R J)) :
    pairMap (push j) (pairMap (pull j) x) = e {j} • x :=
  funext fun i => round _ (x i)

theorem back (x : Box KSGerm.R) :
    once (pull j) (once (push j) x) = x :=
  funext fun _ => KSUniform.right _ _

theorem pairBack (x : Both KSGerm.R) :
    pairMap (pull j) (pairMap (push j) x) = x :=
  funext fun i => back _ (x i)

end
end KSActive