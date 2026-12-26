module

public import TensorFrontiers.TR19.Hopf.Center
public import TensorFrontiers.TR19.Borsuk.Subdivision

/-! Uniform control of every ordered simplex contributing to a refined cochain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

variable {n : ℕ}

structure Mesh (K : Set (Point n)) (D : ℝ) (l : List (Point n)) : Prop where
  inside : ∀ x ∈ l, x ∈ K
  diam : ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D

variable {K : Set (Point n)} {D : ℝ} {l : List (Point n)} {p : (Point n)}

theorem Mesh.cone (h : Mesh (K ∩ Metric.closedBall p D) D l)
    (hp : p ∈ K) (hD : 0 ≤ D) : Mesh K D (p::l) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hp
    exact (h.inside _ hx).1
  intro x hx y hy
  rcases List.mem_cons.mp hx with hx|hx <;> rcases List.mem_cons.mp hy with hy|hy
  · simpa [hx,hy] using hD
  · rw [hx,dist_comm]
    exact Metric.mem_closedBall.mp (h.inside _ hy).2
  · rw [hy]
    exact Metric.mem_closedBall.mp (h.inside _ hx).2
  exact h.diam x hx y hy

theorem Mesh.shrink (h : Mesh K D l) (hD : 0 ≤ D) (hk : l.length ≤ n)
    {z : List (Point n)} (hz : z.Sublist l) :
    Mesh (K ∩ Metric.closedBall (centre l) (rate n*D)) D z := by
  constructor
  · intro y hy
    have hm := hz.subset hy
    refine ⟨h.inside _ hm,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_comm]
    exact centre_shrink hD hm (fun x hx => h.diam x hx y hm) hk
  exact fun x hx y hy => h.diam x (hz.subset hx) y (hz.subset hy)

theorem subdivide_zero {g : Cochain (Point n)} {k : ℕ} (hk : k ≤ n)
    (hK : MidClosed K) (hD : 0 ≤ D) (hl : l.length = k) (h : Mesh K D l)
    (hg : ∀ z : List (Point n), z.length = k → Mesh K (rate n*D) z → g z = 0) :
    subdivide centre k g l = 0 := by
  induction k generalizing g l K with
  | zero =>
    have he : l = [] := by simpa using hl
    subst l
    exact hg [] rfl ⟨by simp,by simp⟩
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons x l =>
      have hc := centre_mem hK (List.cons_ne_nil x l) h.inside
      rw [subdivide_cons]
      apply cob_faces
      intro z hz he
      have hn : z.length = k := by omega
      have hm := h.shrink hD (hl.le.trans hk) hz
      refine ih (by omega) ?_ hn hm ?_
      · intro a ha b hb
        exact ⟨hK a ha.1 b hb.1,ball_mid _ _ a ha.2 b hb.2⟩
      intro w hw hmw
      exact hg _ (by simp [hw]) (hmw.cone hc (mul_nonneg (rate_nonnegative n) hD))

theorem refineN_zero {g : Cochain (Point n)} {k : ℕ} (hk : k ≤ n)
    (hK : MidClosed K) (hD : 0 ≤ D) (hl : l.length = k) (h : Mesh K D l)
    (r : ℕ) (hg : ∀ z : List (Point n), z.length = k → Mesh K (rate n^r*D) z → g z = 0) :
    refineN centre k r g l = 0 := by
  induction r generalizing l D with
  | zero => exact hg l hl (by simpa using h)
  | succ r ih =>
    rw [refineN]
    apply subdivide_zero hk hK hD hl h
    intro z hz hm
    apply ih (mul_nonneg (rate_nonnegative n) hD) hz hm
    rw [← mul_assoc,← pow_succ]
    exact hg

end TensorFrontiers.TR19.Hopf
