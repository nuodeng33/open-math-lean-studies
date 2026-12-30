import KSFullThreePlane

namespace KSClifford.System
open Filter Topology
noncomputable section
variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System ℝ I N)

def normalRay (x y z : I → ℝ) := z - (F.dot x z) • x - (F.dot y z) • y

def swappedRay (x y z : I → ℝ) :=
    (1-F.dot x z ^ 2) • y - (F.dot y z) • (z - (F.dot x z) • x)

def positiveNormal (x y a : I → ℝ) :=
    F.dot x a = 0 ∧ F.dot y a = 0 ∧ 0 < F.dot a a

theorem normalData (x y z : I → ℝ) (ho : F.orthonormal x y) (hz : F.dot z z = 1) :
    F.dot x (F.normalRay x y z) = 0 ∧
    F.dot y (F.normalRay x y z) = 0 ∧
    F.dot (F.normalRay x y z) (F.normalRay x y z) = F.gap x y z := by
  have yx : F.dot y x = 0 := (F.dot_swap _ _).trans ho.2.2
  simp only [normalRay,dot_s,dotLeft,dotScale,dot_m,ho.1,ho.2.1,ho.2.2,hz,yx,gap]
  rw [F.dot_swap z x,F.dot_swap z y]
  exact ⟨by ring,by ring,by ring⟩

theorem swappedData (x y z : I → ℝ) (ho : F.orthonormal x y) (hz : F.dot z z = 1) :
    F.dot x (F.swappedRay x y z) = 0 ∧
    F.dot z (F.swappedRay x y z) = 0 ∧
    F.dot (F.swappedRay x y z) (F.swappedRay x y z) =
      (1-F.dot x z ^ 2) * F.gap x y z := by
  have yx : F.dot y x = 0 := (F.dot_swap _ _).trans ho.2.2
  simp only [swappedRay,dot_s,dotLeft,dotScale,dot_m,ho.1,ho.2.1,ho.2.2,hz,yx,gap]
  rw [F.dot_swap z x,F.dot_swap z y]
  exact ⟨by ring,by ring,by ring⟩

theorem normals (x y z : I → ℝ) (ho : F.orthonormal x y) (hz : F.dot z z = 1)
    (h : 0 < F.gap x y z) :
    F.positiveNormal x y (F.normalRay x y z) ∧
    F.positiveNormal x z (F.swappedRay x y z) := by
  obtain ⟨a,b,c⟩ := F.normalData _ _ _ ho hz
  obtain ⟨u,v,w⟩ := F.swappedData _ _ _ ho hz
  have k : 0 < 1-F.dot x z ^ 2 := by unfold gap at h; nlinarith [sq_nonneg (F.dot y z)]
  exact ⟨⟨a,b,c.symm ▸ h⟩,⟨u,v,by rw [w]; exact mul_pos k h⟩⟩

theorem ray_center (x y z : I → ℝ) (hx : F.dot x z = 0) (hy : F.dot y z = 0) :
    F.normalRay x y z = z ∧ F.swappedRay x y z = y ∧ F.gap x y z = 1 := by
  simp [normalRay,swappedRay,gap,hx,hy]

theorem rayContinuous {X : Type*} [TopologicalSpace X] {s : X} {f g h : X → I → ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (hh : ContinuousAt h s) :
    ContinuousAt (fun t => F.normalRay (f t) (g t) (h t)) s ∧
    ContinuousAt (fun t => F.swappedRay (f t) (g t) (h t)) s := by
  have h1 := F.continuousDot hf hh
  have h2 := F.continuousDot hg hh
  unfold normalRay swappedRay
  constructor <;> fun_prop

end
end KSClifford.System
