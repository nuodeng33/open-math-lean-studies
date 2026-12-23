module

public import StructureCompetition.Physical45.StageBound

/-! Shifted powers through the first two ordinary products. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}

structure Early (b : D → ℝ) (S : D → Bank n) : Prop where
  unit : Wire b S (fun _ => 1)
  input : Wire b S (fun _ => X)
  second : Wire b S (fun _ => X^2)
  fourth : Wire b S (fun _ => X^4)

lemma Early.old (h : Early b S) (p : D → ℝ[X]) : Early b (extend S b p) :=
  ⟨h.unit.old _,h.input.old _,h.second.old _,h.fourth.old _⟩

lemma Early.scalar (h : Early b S) {f : D → ℝ} (hf : Continuous f) :
    Wire b S (fun x => C (f x)) :=
  (h.unit.scale hf).congr fun _ => mul_one _

lemma Early.table (h : Early b S) (a c d : ℝ) : Wire b S (fun _ => quartic a c d) :=
  ((h.fourth.add (h.second.scale (continuous_const (y := a)))).add
    (h.input.scale (continuous_const (y := c)))).add (h.scalar (continuous_const (y := d)))

lemma Early.power (h : Early b S) {τ : D → ℝ} (ht : Continuous τ) :
    Wire b S (fun x => (C (τ x)*X)^2) :=
  (h.second.scale (ht.pow 2)).congr fun _ => by rw [Pi.pow_apply,map_pow,mul_pow]

lemma Early.power_four (h : Early b S) {τ : D → ℝ} (ht : Continuous τ) :
    Wire b S (fun x => (C (τ x)*X)^4) :=
  (h.fourth.scale (ht.pow 4)).congr fun _ => by rw [Pi.pow_apply,map_pow,mul_pow]

theorem starting [CompactSpace D] (hb : Continuous b) :
    ∃ T : D → Bank 4, Stage T ∧ Early b T := by
  let R : D → Bank 2 := fun _ => ![1,X]
  have hu : Wire b R (fun _ => 1) := by
    refine ⟨fun _ => ![1,0],continuous_const,fun x => ?_⟩
    simp [line,R,Fin.sum_univ_two,taylor_one]
  have hx : Wire b R (fun _ => X) := by
    refine ⟨fun x => ![b x,1],continuous_pi fun i => ?_,fun x => ?_⟩
    · fin_cases i
      · exact hb
      exact continuous_const
    simp [line,R,Fin.sum_univ_two,taylor_X,add_comm]
  have hs : Stage R := ⟨1,fun _ => Built.start⟩
  let T := extend R b (fun _ => X*X)
  have h₂ : Wire b T (fun _ => X^2) :=
    (fresh R b (fun _ => X*X)).congr fun _ => (pow_two X).symm
  refine ⟨_,(hs.push hx hx).push h₂ h₂,((hu.old _).old _),((hx.old _).old _),h₂.old _,?_⟩
  exact (fresh T b (fun _ => X^2*X^2)).congr fun _ => (pow_add X 2 2).symm

end
end StructureCompetition.Physical45.Weights
