module

public import TensorFrontiers.TR10.Stability.Basic

/-! Eliminate the summand approaching the new axis by a moving linear map. The map converges even when the coefficients have no bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10.Stability

open Cubic

variable {ι κ : Type}

def PowerLimit (T : Cube ι) (κ : Type) [Fintype κ] : Prop :=
  ∃ (w : ℕ → κ → ℂ) (q : ℕ → κ → ι → ℂ),
    Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T)

abbrev newAxis : ι ⊕ Unit := Sum.inr ()

def dropAxis (a x : ι ⊕ Unit → ℂ) : ι → ℂ :=
  fun i => a newAxis * x (.inl i) - a (.inl i) * x newAxis

private def cut (a : ι ⊕ Unit → ℂ) (T : Cube (ι ⊕ Unit)) : Cube ι :=
  fun i j k =>
    let u := fun x y => a newAxis * T (.inl i) x y - a (.inl i) * T newAxis x y
    let v := fun y => a newAxis * u (.inl j) y - a (.inl j) * u newAxis y
    a newAxis * v (.inl k) - a (.inl k) * v newAxis

private theorem cut_cont :
    Continuous (fun v : (ι ⊕ Unit → ℂ) × Cube (ι ⊕ Unit) => cut v.1 v.2) := by
  unfold cut
  fun_prop

private theorem cut_cubes [Fintype κ] (a : ι ⊕ Unit → ℂ)
    (w : κ → ℂ) (q : κ → ι ⊕ Unit → ℂ) :
    cut a (cubes w q) = cubes w (fun j => dropAxis a (q j)) := by
  funext i j k
  simp only [cut,cubes,tri,dropAxis,Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem remove_last [Fintype κ] (w : κ ⊕ Unit → ℂ)
    (q : κ ⊕ Unit → ι ⊕ Unit → ℂ) :
    cut (q newAxis) (cubes w q) =
      cubes (fun j : κ => w (.inl j)) (fun j => dropAxis (q newAxis) (q (.inl j))) := by
  rw [cut_cubes]
  have hz : dropAxis (q newAxis) (q newAxis) = 0 := by
    funext i
    simp only [dropAxis,Pi.zero_apply,mul_comm,sub_self]
  funext i j k
  simp [cubes,tri,Fintype.sum_sum_type,newAxis] at hz ⊢
  rw [hz]
  simp

/-- Every putative decomposition of the padded tensor at the full
flattening budget yields one of the unpadded tensor at one fewer term. -/
theorem cancel [Fintype ι] [Fintype κ] [DecidableEq κ]
    {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}
    (hr : Rigid (addOne T) (extendPoints p) (extendWeights c))
    (h : PowerLimit (addOne T) (κ ⊕ Unit)) : PowerLimit T κ := by
  obtain ⟨w,q,hq⟩ := h
  obtain ⟨u,A,hu,hA⟩ := Normalize.matched hr hq
  have ha := tendsto_pi_nhds.mp hA newAxis
  have ht := (cut_cont.tendsto _).comp (ha.prodMk_nhds hu)
  have hlim : cut (extendPoints p newAxis) (addOne T) = T := by
    funext i j k
    simp [cut,extendPoints,addOne]
  rw [hlim] at ht
  refine ⟨fun s j => u s (.inl j),fun s j => dropAxis (A s newAxis) (A s (.inl j)),?_⟩
  exact ht.congr' (Eventually.of_forall fun s => remove_last (u s) (A s))

end TensorFrontiers.TR10.Stability
