import KSFullPullBase

namespace KSPull
open KSSmooth KSSeed KSDegree KSChern KSClifford
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {T D : Period → Pair → R2} {g : Pair → R2} {L : LatticeMap} {p q : ℤ}
    {A : Pair → Pair → R2}
variable (M : Map)

def pulled (h : Compatible D A) : Forms (Fin 2) where
  toFun v x := A (M.π v) (M.π x)
  map_add' := by intro u v;funext x;rw [map_add,h.1];rfl
  map_smul' := by intro r v;funext x;rw [map_smul,h.2.1];rfl

theorem pulledAt (h : Compatible D A) (u x : KSChern.V) :
    pulled M h u x = A (M.π u) (M.π x) := rfl

theorem moved (c : Change T g L p q) (h : Compatible (transition L p q) A) :
    Descends (deck M c) (pulled M h) := by
  refine ⟨fun v => (unpack (h.2.2.1 _)).comp M.π.contDiff,
    fun v x => h.2.2.2.1 _ _,?_⟩
  intro a v
  funext x
  change A (M.π v) (M.π (x+KSTorus.lattice a))*transition L p q (M.labels a) (M.π x) +
      dd v (fun z => transition L p q (M.labels a) (M.π z)) x =
    transition L p q (M.labels a) (M.π x)*A (M.π v) (M.π x)
  rw [map_add,M.base,directional M (transitionSmooth _ _ _ _),add_comm,h.2.2.2.2]

theorem natural (h : Compatible D A) (x u v : KSChern.V) :
    field (pulled M h) u v x = curvature A (M.π x) (M.π u) (M.π v) := by
  change dd u (fun z => A (M.π v) (M.π z)) x - dd v (fun z => A (M.π u) (M.π z)) x + _ = _
  rw [directional M (h.2.2.1 _),directional M (h.2.2.1 _)]
  rfl

def baseConn (L : LatticeMap) (p q : ℤ) := pulled M (zeroModel L p q)
def trueConn (c : Change T g L p q) := pulled M (trueModel c)

theorem compare (c : Change T g L p q) :
    KSTorus.homologous (KSTorus.curv (KSChern.normalized (trueConn M c)))
      (KSTorus.curv (KSChern.normalized (baseConn M L p q))) :=
  normHomologous (moved M c (trueModel c)) (moved M c (zeroModel _ _ _))

theorem splitField (L : LatticeMap) (p q : ℤ) (x u v : KSChern.V) :
    field (baseConn M L p q) u v x =
       diag (flux L p (M.π x) (M.π u) (M.π v))
         (flux L q (M.π x) (M.π u) (M.π v)) := by
  rw [baseConn,natural,principal]

end
end KSPull