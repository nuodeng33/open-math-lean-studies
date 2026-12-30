import FuseLocal

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Q : QuadraticForm ℝ V} {f g : V →ₗ[ℝ] ℝ} {x : V}
variable {I : Type*} [Fintype I] [Nontrivial I] {E : I → I → Prop} {w : I → ℝ}
variable {s t : I → V →ₗ[ℝ] ℝ} {P : V → Prop}

def neighborhood (P : V → Prop) (x : V) :=
    P x ∧ ∀ y : V, ∃ a : ℝ, a ≠ 0 ∧ P (x+a • y) ∧ P (x-a • y)

def fits (E : I → I → Prop) (w : I → ℝ) (s t : I → V →ₗ[ℝ] ℝ)
    (Q : QuadraticForm ℝ V) (x : V) :=
    stable E (fun i => w i*s i x) ∧
    (∀ i j, E i j → (s i x-s j x)*(t i x-t j x) ≤ 4*Q x) ∧
    Q x ≤ ∑ i, w i * (s i x * t i x)

theorem has_edge (hm : stable E (fun i => w i * s i x)) : ∃ i j, E i j := by
  by_contra! hn
  let i := Classical.arbitrary I
  exact (negative hm i (hn i)).not_ge (source hm i fun j => hn j i).le

theorem at_point (hq : 0 ≤ Q x) (hd : twoLayers E)
    (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (ha : fits E w s t Q x)
    {i j : I} (hij : E i j) :
    4*Q x = (s i - s j) x * (t i - t j) x :=
  ((common_loss (s := fun i => s i x) (t := fun i => t i x)
    hq hd hw h1 ha.1 ha.2.1 ha.2.2).2 _ _ hij).1.symm

theorem every_edge (hq : ∀ y, 0 ≤ Q y) (hd : twoLayers E)
    (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (ha : neighborhood (fits E w s t Q) x) {i j : I} (hij : E i j) :
    ∀ y, 4*Q y = (s i - s j) y * (t i - t j) y := by
  apply globalize (at_point (hq _) hd hw h1 ha.1 hij)
  intro y
  obtain ⟨a,hn,hp,hm⟩ := ha.2 y
  exact ⟨a,hn,at_point (hq _) hd hw h1 hp hij,at_point (hq _) hd hw h1 hm hij⟩

theorem required_shape (hq : ∀ y, 0 ≤ Q y) (hd : twoLayers E)
    (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (ha : neighborhood (fits E w s t Q) x) :
    (∃ i j, E i j) ∧ ∀ i j, E i j →
      (∀ y, 4*Q y = (s i - s j) y * (t i - t j) y) ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ y, Q y = c * ((s i - s j) y)^2 := by
  refine ⟨has_edge ha.1.1, fun i j hij => ?_⟩
  have he := every_edge hq hd hw h1 ha hij
  obtain ⟨hp,hn⟩ := (signs hd hw ha.1.1).2 i j hij
  exact ⟨he,one_square (x := x) hq he (sub_pos.mpr (hn.trans hp)).ne'⟩

end
end ExactEdges
