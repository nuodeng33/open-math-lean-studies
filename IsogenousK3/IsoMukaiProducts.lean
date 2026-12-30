import IsoMukaiAnalytic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section

namespace IsoMukai

open Set
open scoped Manifold ContDiff

variable {S T ι κ : Type*} [TopologicalSpace S] [TopologicalSpace T]
  (U : Cover S ι) (V : Cover T κ)

def Cover.prod : Cover (S × T) (ι × κ) where
  U i := U.U i.1 ×ˢ V.U i.2
  isOpen _ := (U.isOpen _).prod (V.isOpen _)
  indexAt x := (U.indexAt x.1, V.indexAt x.2)
  mem x := ⟨U.mem x.1, V.mem x.2⟩

variable {V} (α : Multiplier V ℂ)

def Multiplier.last : Multiplier (U.prod V) ℂ where
  value i j k x := α.value i.2 j.2 k.2 x.2
  cont i j k := (α.cont i.2 j.2 k.2).comp continuous_snd.continuousOn
    (fun _ h => ⟨⟨h.1.1.2,h.1.2.2⟩,h.2.2⟩)
  normal _ _ _ h := α.normal _ _ _ ⟨h.1.2,h.2.2⟩
  reverse _ _ _ _ h := α.reverse _ _ _ _ ⟨⟨h.1.1.2,h.1.2.2⟩,h.2.2⟩
  cocycle _ _ _ _ _ h := α.cocycle _ _ _ _ _ ⟨⟨⟨h.1.1.1.2,h.1.1.2.2⟩,h.1.2.2⟩,h.2.2⟩

def p13 (x : S × S × T) : S × T := (x.1,x.2.2)

def p23 (x : S × S × T) : S × T := x.2

def anchor (o : S) (x : S × T) : S × T := (o,x.2)

def r13 : Refinement (α.last U) ((α.last U).last U) p13 where
  index i := (i.1,i.2.2)
  maps _ _ h := ⟨h.1,h.2.2⟩
  value _ _ _ _ _ := rfl

def r23 : Refinement (α.last U) ((α.last U).last U) p23 where
  index := Prod.snd
  maps _ _ h := h.2
  value _ _ _ _ _ := rfl

def rAnchor (o : S) : Refinement (α.last U) (α.last U) (anchor o) where
  index i := (U.indexAt o,i.2)
  maps _ _ h := ⟨U.mem o,h.2⟩
  value _ _ _ _ _ := rfl

variable {U α} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  (P : Twisted (α.last U) D)

/-- Ordinary E on S × S × T. -/
def tripleCore : VectorBundleCore ℂ (S × S × T) (D →L[ℂ] D) (ι × ι × κ) :=
  (P.pull (continuous_fst.prodMk continuous_snd.snd) (r13 U α)).homCore
    (P.pull continuous_snd (r23 U α))

/-- Ordinary F on S × T. -/
def pairCore (o : S) : VectorBundleCore ℂ (S × T) (D →L[ℂ] D) (ι × κ) :=
  P.homCore (P.pull (continuous_const.prodMk continuous_snd) (rAnchor U α o))

theorem triple_transition (i j : ι × ι × κ) (x : S × S × T) (L : D →L[ℂ] D) (v : D) :
    (tripleCore P).coordChange i j x L v =
      P.T (i.1,i.2.2) (j.1,j.2.2) (p13 x) (L (P.T j.2 i.2 (p23 x) v)) := rfl

theorem pair_transition (o : S) (i j : ι × κ) (x : S × T) (L : D →L[ℂ] D) (v : D) :
    (pairCore P o).coordChange i j x L v =
      P.T i j x (L (P.T (U.indexAt o,j.2) (U.indexAt o,i.2) (o,x.2) v)) := rfl

variable {ES HS ET HT : Type*}
  [NormedAddCommGroup ES] [NormedSpace ℂ ES] [TopologicalSpace HS] [ChartedSpace HS S]
  [NormedAddCommGroup ET] [NormedSpace ℂ ET] [TopologicalSpace HT] [ChartedSpace HT T]
  {I : ModelWithCorners ℂ ES HS} {J : ModelWithCorners ℂ ET HT}

/-- Both ordinary analytic bundles from one kernel on a product cover. -/
theorem products_holomorphic (hP : P.Holomorphic (I.prod J)) (o : S) :
    ContMDiffVectorBundle ω (D →L[ℂ] D) (tripleCore P).Fiber (I.prod (I.prod J)) ∧
    ContMDiffVectorBundle ω (D →L[ℂ] D) (pairCore P o).Fiber (I.prod J) := by
  have h13 : ContMDiff (I.prod (I.prod J)) (I.prod J) ω (@p13 S T) :=
    contMDiff_fst.prodMk contMDiff_snd.snd
  have h23 : ContMDiff (I.prod (I.prod J)) (I.prod J) ω (@p23 S T) := contMDiff_snd
  have hA : ContMDiff (I.prod J) (I.prod J) ω (@anchor S T o) :=
    contMDiff_const.prodMk contMDiff_snd
  exact ⟨Twisted.holomorphic_kernel_product hP h13 h23 (r13 U α) (r23 U α),
    Twisted.holomorphic_hom hP (Twisted.holomorphic_pull hP hA (rAnchor U α o))⟩

end IsoMukai
