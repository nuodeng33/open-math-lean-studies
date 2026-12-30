import FuseAcross

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Q : QuadraticForm ℝ V} {f g : V →ₗ[ℝ] ℝ} {x : V}
variable {I : Type*} [Fintype I] [Nontrivial I] {E : I → I → Prop} {w : I → ℝ}
variable {s t : I → V →ₗ[ℝ] ℝ} {P : V → Prop}

open Filter Topology
def along (P : V → Prop) (x : V) :=
  P x ∧ ∀ y : V, ∀ᶠ a : ℝ in 𝓝 0, P (x+a • y)

def pathModel (E : I → I → Prop) (w : I → ℝ) (s t : I → V →ₗ[ℝ] ℝ)
    (Q : QuadraticForm ℝ V) (x : V) :=
    stable E (fun i => w i*s i x) ∧
    constrained E (fun i => s i x) (fun i => t i x) (Q x) ∧
    Q x ≤ ∑ i, w i * (s i x * t i x)

theorem both_signs (h : along P x) : neighborhood P x := by
  refine ⟨h.1,fun y => ?_⟩
  have hf := (h.2 y).and (h.2 (-y))
  obtain ⟨a,⟨ha,hb⟩,he⟩ := ((hf.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  exact ⟨a,(show 0 < a from he).ne',ha,by simpa [sub_eq_add_neg] using hb⟩

theorem nearby_positive (hf : 0 < f x) (y : V) :
    ∀ᶠ a : ℝ in 𝓝 0, 0 < f (x+a • y) := by
  have hc : Continuous (fun a : ℝ => f x + a*f y) := by fun_prop
  have hh := hc.continuousAt (x := 0)
  have ho := hh.eventually (lt_mem_nhds (show 0 < f x + 0*f y by simpa using hf))
  simpa [Filter.Eventually,smul_eq_mul] using ho

end
end ExactEdges
