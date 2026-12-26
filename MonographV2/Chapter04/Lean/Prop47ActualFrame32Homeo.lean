import DropUnion.FramePublicAPI
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
open scoped InnerProductSpace
noncomputable section

/-- Same native finite-coordinate type as TauCeti.finiteOrthonormalFrame ℝ 8 32. -/
abbrev Prop47NativeFrame32 := {F:Fin 8→Fin 32→ℝ //
    Orthonormal ℝ (fun i => (WithLp.toLp 2 (F i):EuclideanSpace ℝ (Fin 32)))}
abbrev Prop47FramePi31 := {F:Fin 8→E32 // IsFrame8Pi31 F}

def prop47Drop32 (x:E32):Fin 32→ℝ := fun i=>x i.castSucc

def prop47Append32 (x:Fin 32→ℝ):E32 := @Fin.snoc 32 (fun _ : Fin 33=>ℝ) x 0

@[simp] lemma prop47Append32_last (x:Fin 32→ℝ):prop47Append32 x (Fin.last 32)=0 := by
  simp only [prop47Append32,Fin.snoc_last]

lemma prop47Drop32_continuous : Continuous prop47Drop32 :=
  continuous_pi fun i=>continuous_apply i.castSucc

lemma prop47Append32_continuous : Continuous prop47Append32 := by
  refine continuous_pi fun k=>?_
  refine Fin.lastCases ?_ (fun i=>?_) k
  · change Continuous (fun x : Fin 32→ℝ => prop47Append32 x (Fin.last 32))
    simp only [prop47Append32_last]
    exact continuous_const
  · simpa [prop47Append32] using (continuous_apply i:Continuous (fun x:Fin 32→ℝ=>x i))

lemma prop47Drop32_append (x:Fin 32→ℝ):prop47Drop32 (prop47Append32 x)=x := by
  ext i;simp [prop47Drop32,prop47Append32]

lemma prop47Append32_drop {x:E32} (hx:inPi31 x):prop47Append32 (prop47Drop32 x)=x := by
  ext k
  refine Fin.lastCases ?_ (fun i=>?_) k
  · rw [prop47Append32_last]
    exact hx.symm
  · simp [prop47Append32,prop47Drop32]

lemma prop47Drop32_inner {x y:E32} (hx:inPi31 x) (hy:inPi31 y):
    ⟪(WithLp.toLp 2 (prop47Drop32 x):EuclideanSpace ℝ (Fin 32)),
       (WithLp.toLp 2 (prop47Drop32 y):EuclideanSpace ℝ (Fin 32))⟫_ℝ = dot33 x y := by
  have hsum:dot33 x y = ∑ i:Fin 32, x i.castSucc*y i.castSucc := by
    unfold dot33
    rw [Fin.sum_univ_castSucc]
    unfold inPi31 at hx hy
    rw [hx,hy,mul_zero,add_zero]
  rw [hsum,PiLp.inner_apply]
  simp only [RCLike.inner_apply',conj_trivial,prop47Drop32]

/-- Exact homeomorphism from the original frames in Pi31 to Euclidean native
32-coordinate orthonormal frames. It drops only the proved-zero coordinate. -/
def prop47Frame32To (F:Prop47FramePi31):Prop47NativeFrame32 :=
  ⟨fun i=>prop47Drop32 (F.val i),by
    rw [orthonormal_iff_ite]
    intro i j
    rw [prop47Drop32_inner (F.property.2 i) (F.property.2 j)]
    exact F.property.1 i j⟩

def prop47Frame32From (F:Prop47NativeFrame32):Prop47FramePi31 :=
  ⟨fun i=>prop47Append32 (F.val i),by
    have hi (i:Fin 8):inPi31 (prop47Append32 (F.val i)):=by
      exact prop47Append32_last _
    refine ⟨?_,hi⟩
    intro i j
    rw [←prop47Drop32_inner (hi i) (hi j),prop47Drop32_append,prop47Drop32_append]
    exact (orthonormal_iff_ite.mp F.property) i j⟩

def prop47Frame32Homeo : Prop47FramePi31 ≃ₜ Prop47NativeFrame32 where
  toFun:=prop47Frame32To
  invFun:=prop47Frame32From
  left_inv F:=by ext i k;exact congrFun (prop47Append32_drop (F.property.2 i)) k
  right_inv F:=by ext i k;exact congrFun (prop47Drop32_append (F.val i)) k
  continuous_toFun:=by
    have h:Continuous (fun F:Prop47FramePi31=>fun i:Fin 8=>prop47Drop32 (F.val i)):=
      continuous_pi fun i=>prop47Drop32_continuous.comp ((continuous_apply i).comp continuous_subtypeVal)
    exact h.subtype_mk (fun F=>(prop47Frame32To F).property)
  continuous_invFun:=by
    have h:Continuous (fun F:Prop47NativeFrame32=>fun i:Fin 8=>prop47Append32 (F.val i)):=
      continuous_pi fun i=>prop47Append32_continuous.comp ((continuous_apply i).comp continuous_subtypeVal)
    exact h.subtype_mk (fun F=>(prop47Frame32From F).property)

#print axioms prop47Frame32Homeo
end
end MultiplicationBudget.DropUnion
