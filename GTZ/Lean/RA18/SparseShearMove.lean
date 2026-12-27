module

public import RA18.SparseShearKeep
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! All old contacts use one rank-one motion. Inactive tests stay strictly negative. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Shear
open Matrix Finset Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A B : Matrix ι (Fin r) ℝ} {w v b : ι → ℝ} {h x : Fin r → ℝ} {S : Finset ι}

/-- Choose a kernel test independently at every tight selection.
A shear blocks its motion on either the argument side or the output side. -/
def Split (A : Matrix ι (Fin r) ℝ) (w b : ι → ℝ) (h : Fin r → ℝ) (k : ℝ) :=
  ∀ S ∈ tightSets A w, ∃ x, x ≠ 0 ∧ gap A w S x = 0 ∧
    (h ⬝ᵥ x = 0 ∨ ((∑ i ∈ S, b i * (A *ᵥ x) i) = 0 ∧ Control A w b S k))

variable {k : ℝ}

theorem Split.nearby (hp : Split A w b h k) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ S : Finset ι, S.card = r →
      ∃ y, y ≠ 0 ∧ ∑ i ∈ S, ((move A b h t *ᵥ y) i)^2 ≤
        cost A w y - t^2 * k * (h ⬝ᵥ y)^2 := by
  rw [Filter.eventually_all]
  intro S
  by_cases hc : S.card = r
  · by_cases hg : Wins A w S
    · obtain ⟨x,hx,hz,ho⟩ := hp S (mem_tight.mpr ⟨hc,hg⟩)
      exact Eventually.of_forall fun t _ => keeps hg hx hz ho t
    unfold Wins at hg
    push Not at hg
    obtain ⟨x,hx⟩ := hg
    have hn : x ≠ 0 := by
      intro hh
      simp [hh] at hx
    let f := fun t : ℝ => (∑ i ∈ S, ((move A b h t *ᵥ x) i)^2) + t^2 * k * (h ⬝ᵥ x)^2
    have hf : Continuous f := by
      simp only [f,move_apply]
      fun_prop
    have hs : f 0 < cost A w x := by
      simp only [f,move_apply,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
      exact hx
    exact (hf.continuousAt.eventually (gt_mem_nhds hs)).mono fun _ h' _ => ⟨x,hn,le_sub_iff_add_le.mpr h'.le⟩
  exact Eventually.of_forall fun _ h' => (hc h').elim

theorem Split.fixed (hp : Split A w b h k) (hm : Minimum A w)
    (p : ℝ → ι → ℝ) (hlim : Tendsto p (𝓝 0) (𝓝 w))
    (hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, cost (move A b h t) (p t) x = cost A w x - t^2 * k * (h ⬝ᵥ x)^2) :
    ∀ᶠ t : ℝ in 𝓝 0, Obstructed (move A b h t) (p t) ∧ (∑ i, w i) ≤ ∑ i, p t i := by
  have hw : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < p t i := by
    rw [Filter.eventually_all]
    exact fun i => (tendsto_pi_nhds.mp hlim i).eventually (lt_mem_nhds (hm.pos i))
  have hu : Tendsto (move A b h) (𝓝 0) (𝓝 A) := by
    have hf : Continuous (move A b h) := by
      refine continuous_matrix fun i j => ?_
      simp only [move,of_apply]
      fun_prop
    simpa only [show move A b h 0 = A by ext; simp [move]] using hf.tendsto 0
  filter_upwards [hw,hc,hp.nearby,
    (hu.prodMk_nhds hlim).eventually (Excess.regular hm.full hm.pos)] with t ht he hn hu'
  have ho : Obstructed (move A b h t) (p t) := by
    intro S hs
    obtain ⟨y,hy,hg⟩ := hn S hs
    refine ⟨y,hy,?_⟩
    rw [gap,he]
    exact sub_nonpos.mpr hg
  exact ⟨ho,hm.least _ _ hu'.1 ht ho⟩

end RA18.Weight.Shear
