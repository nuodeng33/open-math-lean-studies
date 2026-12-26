module

public import TensorFrontiers.TR19.Hopf.Patches
public import TensorFrontiers.TR19.Hopf.Product
public import TensorFrontiers.TR19.Hopf.Hemi

/-! Geometric realization of a hemisphere family to any prescribed mesh size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

variable {n i : ℕ}

def OnFace (i : ℕ) (l : List (Point n)) : Prop :=
  ∃ s : Signs, ∀ x ∈ l, ∃ j ≤ i, x = point n s j

theorem OnFace.neg {l : List (Point n)} (h : OnFace i l) : OnFace i (l.map Neg.neg) := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun a => !(s a),?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := hs y hy
  refine ⟨j,hj,?_⟩
  cases he : s j <;> simp [point,he]

theorem OnFace.next {l : List (Point n)} (h : OnFace i l) :
    OnFace (i+1) (axis n (i+1)::l) := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun a => if a = i+1 then true else s a,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨i+1,le_rfl,by simp [point]⟩
  obtain ⟨j,hj,rfl⟩ := hs x hx
  exact ⟨j,by omega,by simp [point,show j ≠ i+1 by omega]⟩

theorem hemi_zero {g : Cochain (Point n)}
    (hg : ∀ l : List (Point n), l.length=i+1 → OnFace i l → g l = 0) :
    hemi (axis n) i g = 0 := by
  induction i generalizing g with
  | zero =>
    apply hg _ rfl
    refine ⟨fun _ => true,?_⟩
    intro x hx
    exact ⟨0,le_rfl,List.mem_singleton.mp hx⟩
  | succ i ih =>
    rw [hemi_succ]
    apply ih
    intro l hl ho
    have h1 := hg _ (by simp [hl]) ho.next
    have h2 := hg _ (by simp [hl]) ho.neg.next
    exact (congrArg₂ (· + ·) h1 h2).trans (zero_add _)

def refinedFamily (n r : ℕ) : Family (Point n) where
  top := n
  good := Mesh (shell n) (rate n ^ r * 2)
  away := fun _ h _ hx => shell_ne_zero (h.inside _ hx)
  run := refined (axis n) centre r
  single := ⟨axis n 0,fun f => refineN_single centre centre_single r f (axis n 0)⟩
  step := refined_step (axis n) centre centre_neg r
  support := by
    intro k hk f hg
    change hemi (axis n) k (refineN centre (k+1) r f) = 0
    apply hemi_zero
    intro l hl h
    obtain ⟨s,hs⟩ := h
    have hm : Mesh (patch n s) 2 l := by
      apply patch_mesh
      intro x hx
      obtain ⟨j,hj,rfl⟩ := hs x hx
      exact point_mem s (hj.trans_lt hk)
    apply refineN_zero hk (patch_mid s) (by norm_num) hl hm
    intro z hz hh
    exact hg z hz ⟨fun x hx => patch_shell s (hh.inside _ hx),hh.diam⟩

theorem fine_scale (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, rate n ^ r * 2 < ε := by
  have ht : Filter.Tendsto (fun r : ℕ => rate n ^ r * 2) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonnegative n) (rate_lt_one n)).mul_const
        (2 : ℝ)
  exact (ht.eventually (gt_mem_nhds he)).exists

end TensorFrontiers.TR19.Hopf
