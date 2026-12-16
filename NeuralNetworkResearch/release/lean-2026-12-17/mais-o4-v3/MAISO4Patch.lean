import MAISO4Opening
import MAISO4Balance

/-! # A finite chart cover without selecting any continuously varying optimizer -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K : ℝ} {i j k : Fin 3} {W : W3} {b : X3}

def Patch (K : ℝ) (W : W3) (b : X3) (i j k : Fin 3) : Prop :=
  (∀ l, |G W l l - 1| < 1/4096) ∧ (∀ l, |b l| < 1/4096) ∧
  |G W i j + 1| < 1/4096 ∧ |G W i k| < 1/4096 ∧ |G W j k| < 1/4096 ∧
  K*(G W i i+G W j j+2*G W i j) < 1/500

theorem patch_exists (K : ℝ) : ∀ᶠ q in small, ∀ W b, Low q W b →
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Patch K W b i j k := by
  let good : Set Domain := {p | ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Patch K (frame p) p.2.2 i j k}
  have hop : IsOpen good := by
    simp only [good,setOf_exists]
    refine isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun k => ?_
    by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · obtain ⟨h₁,h₂,h₃⟩ := hd
      simp only [h₁,h₂,h₃,Patch,setOf_and,setOf_forall]
      simp only [G,frame,Matrix.mul_apply, Matrix.of_apply,Matrix.transpose_apply]
      repeat' first | contradiction | apply IsOpen.inter | apply isOpen_iInter_of_finite; intro l |
        apply isOpen_lt <;> fun_prop
    · have hg : ∀ p : Domain, ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Patch K (frame p) p.2.2 i j k) :=
        fun _ u => hd ⟨u.1,u.2.1,u.2.2.1⟩
      simp [hg]
  apply localize good hop
  rintro W b ⟨rfl,hd,⟨i,j,k,h₁,h₂,h₃,he,hf,hg⟩⟩
  refine ⟨i,j,k,h₁,h₂,h₃,?_⟩
  change Patch K W 0 i j k
  norm_num [Patch,hd,he,hf,hg]

theorem Patch.bounds (h : Patch K W b i j k) (l : Fin 3) :
    99/100 ≤ G W l l ∧ G W l l ≤ 101/100 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (h.1 l)
  constructor <;> linarith

theorem Patch.opening (h : Patch K W b i j k) (d : ℝ) :
    G W i i+G W j j+2*G W i j ≤ (11/5)*((G W i k)^2+(G W j k)^2)+
      4*((G W i i-d)^2+(G W j j-d)^2) := by
  have hu : G W i j ≤ -99/100 := by linarith [(abs_lt.mp h.2.2.1).2]
  exact transverse_bound d (h.bounds i).1 (h.bounds j).1 (h.bounds k).1 (h.bounds k).2 hu
    (by linarith [h.2.2.2.1]) (by linarith [h.2.2.2.2.1])
    (by linarith only [G_bound W i j]) (transverse W i j k)

#print axioms patch_exists

end
end MAIS.O4.Endpoint
