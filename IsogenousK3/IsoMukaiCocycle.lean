import Mathlib.Topology.VectorBundle.Basic

/-! Descent of ordinary Hom bundles from two systems of projective
transition functions on a common refinement. This file treats the
topological realization, without asserting algebraicity. -/

noncomputable section

namespace IsoMukai

open Set ContinuousLinearMap

structure Cover (X ι : Type*) [TopologicalSpace X] where
  U : ι → Set X
  isOpen : ∀ i, IsOpen (U i)
  indexAt : X → ι
  mem : ∀ x, x ∈ U (indexAt x)

variable {X ι : Type*} [TopologicalSpace X] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {U : Cover X ι}

/-- A normalized alternating Čech multiplier on an open cover. -/
structure Multiplier (U : Cover X ι) (𝕜 : Type*) [NontriviallyNormedField 𝕜] where
  value : ι → ι → ι → X → 𝕜
  cont : ∀ i j k, ContinuousOn (value i j k) (U.U i ∩ U.U j ∩ U.U k)
  normal : ∀ i j, ∀ x ∈ U.U i ∩ U.U j, value i j i x = 1
  reverse : ∀ i j k, ∀ x ∈ U.U i ∩ U.U j ∩ U.U k, value i j k x * value k j i x = 1
  cocycle : ∀ i j k l, ∀ x ∈ U.U i ∩ U.U j ∩ U.U k ∩ U.U l,
    value i j k x * value i k l x = value j k l x * value i j l x

/-- Local changes of frame from chart i to chart j compose up to the
specified scalar. -/
structure Twisted (α : Multiplier U 𝕜) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] where
  T : ι → ι → X → E →L[𝕜] E
  cont : ∀ i j, ContinuousOn (T i j) (U.U i ∩ U.U j)
  self : ∀ i, ∀ x ∈ U.U i, ∀ v, T i i x v = v
  comp : ∀ i j k, ∀ x ∈ U.U i ∩ U.U j ∩ U.U k, ∀ v,
    T j k x (T i j x v) = α.value i j k x • T i k x v

namespace Twisted

variable {α : Multiplier U 𝕜} {E D : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  (P : Twisted α E) (Q : Twisted α D)

theorem reverse (i j : ι) {x : X} (hx : x ∈ U.U i ∩ U.U j) (v : E) :
    P.T j i x (P.T i j x v) = v := by
  rw [P.comp i j i x ⟨hx,hx.1⟩, α.normal _ _ _ hx, one_smul, P.self i x hx.1]

def homChange (i j : ι) (x : X) : (D →L[𝕜] E) →L[𝕜] (D →L[𝕜] E) :=
  (compL 𝕜 D E E (P.T i j x)).comp ((compL 𝕜 D D E).flip (Q.T j i x))

theorem homChange_apply (i j : ι) (x : X) (f : D →L[𝕜] E) (v : D) :
    P.homChange Q i j x f v = P.T i j x (f (Q.T j i x v)) := rfl

theorem homChange_comp (i j k : ι) {x : X} (hx : x ∈ U.U i ∩ U.U j ∩ U.U k)
    (f : D →L[𝕜] E) :
    P.homChange Q j k x (P.homChange Q i j x f) = P.homChange Q i k x f := by
  ext v
  simp only [homChange_apply, P.comp i j k x hx,
    Q.comp k j i x ⟨⟨hx.2,hx.1.2⟩,hx.1.1⟩, map_smul, smul_smul,
    α.reverse k j i x ⟨⟨hx.2,hx.1.2⟩,hx.1.1⟩, one_smul]

theorem homChange_continuous (i j : ι) :
    ContinuousOn (P.homChange Q i j) (U.U i ∩ U.U j) := by
  have h := Q.cont j i
  rw [inter_comm] at h
  exact ((compL 𝕜 D E E).continuous.comp_continuousOn (P.cont i j)).clm_comp
    ((compL 𝕜 D D E).flip.continuous.comp_continuousOn h)

/-- Gluing data for P ⊗ Qᵛ, with the scalar multiplier cancelled. -/
def homCore : VectorBundleCore 𝕜 X (D →L[𝕜] E) ι where
  baseSet := U.U
  isOpen_baseSet := U.isOpen
  indexAt := U.indexAt
  mem_baseSet_at := U.mem
  coordChange := P.homChange Q
  coordChange_self i x hx f := by
    ext v
    rw [homChange_apply, P.self i x hx, Q.self i x hx]
  coordChange_comp i j k _ hx := P.homChange_comp Q i j k hx
  continuousOn_coordChange := P.homChange_continuous Q

theorem hom_bundle : VectorBundle 𝕜 (D →L[𝕜] E) (P.homCore Q).Fiber :=
  (P.homCore Q).vectorBundle

end Twisted

end IsoMukai
