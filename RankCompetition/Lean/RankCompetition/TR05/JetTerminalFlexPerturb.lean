module

public import RankCompetition.TR05.JetCircuitFresh

/-!
Choose a free radial list whose left coefficients also span a prescribed
coordinate set after restriction to that set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

open Circuit RankCompetition.TR05.Group Polynomial

namespace Perturb

variable {A B : Type} {n : ℕ} {P : Finset A} (f : ↥P ↪ Fin n)

def sample (B : Type) : Seed A B :=
  ((fun a => if h : a ∈ P then X^(f ⟨a,h⟩).val else 0,0),0)

def test (z : Seed A B) : (↥P → ℝ) →ₗ[ℝ] (↥P → ℝ) :=
  Fintype.linearCombination ℝ (fun i : ↥P => fun a : ↥P => dx z (f i).val a.val)

theorem at_sample (B : Type) : Function.Injective (test f (sample f B)) := by
  have he (v : ↥P → ℝ) : test f (sample f B) v = v := by
    funext x
    simp [test,Fintype.linearCombination_apply,Finset.sum_apply,dx,sample,
      coeff_X_pow,← Fin.ext_iff]
  intro v w h
  simpa only [he] using h

theorem polynomial (v : ↥P → ℝ) :
    PMap (fun z : Seed A B => test f z v) := by
  refine PMap.sum univ (z:=fun i (z : Seed A B) =>
    v i • (fun a : ↥P => dx z (f i).val a.val)) fun i _ => PMap.smul (.const _) ?_
  exact PMap.linear (⟨⟨fun z a => dx z (f i).val a.val, fun u w => by ext; simp [dx]⟩,
    fun c u => by ext; simp [dx]⟩ : Seed A B →ₗ[ℝ] (↥P → ℝ))

variable [Fintype A] [Fintype B]

theorem line_poly (p : ℕ) : PMap (fun z : Seed A B => line z p) := by
  simp_rw [convolution]
  refine PMap.sum _ (z:=fun i z => outer (dx z i) (dy z (p-i))) fun i _ => ?_
  apply poly_pi
  intro v
  exact (IsPoly.linear (⟨⟨fun z => dx z i v.1, fun u w => by simp [dx]⟩,
    fun c u => by simp [dx]⟩ : Seed A B →ₗ[ℝ] ℝ)).mul
      (IsPoly.linear (⟨⟨fun z => dy z (p-i) v.2, fun u w => by simp [dy]⟩,
        fun c u => by simp [dy]⟩ : Seed A B →ₗ[ℝ] ℝ))

theorem together (W : Space A B) (hw : finrank ℝ W + n ≤ Fintype.card A * Fintype.card B) :
    ∃ y : Seed A B, Apart W.subtype (range n) (line y) ∧ Function.Injective (test f y) := by
  obtain ⟨y,hy⟩ := free_grid W n hw
  let e (t : ℝ) := y + t • (sample f B - y)
  have he : PMap e := PMap.add (.const _)
    (PMap.smul (IsPoly.linear LinearMap.id) (.const _))
  have h₀ : General (fun t => Apart W.subtype (range n) (line (e t))) := by
    refine general_apart (s:=range n) (L:=fun _ => W.subtype) (f:=fun t => line (e t))
      (a:=(0:ℝ)) (fun _ => .const _) (fun p => (line_poly p).comp he) ?_
    simpa [e] using hy
  have h₁ := general_injective (fun t => test f (e t))
    (fun v => (polynomial f v).comp he) (a:=(1:ℝ)) (by simpa [e] using at_sample f B)
  obtain ⟨t,ht⟩ := (h₀.and h₁).some
  exact ⟨e t,ht⟩

end Perturb

theorem choose_passive {A B : Type} [Fintype A] [Fintype B] (W : Space A B)
    (n : ℕ) (P : Finset A) (hp : P.card ≤ n)
    (hw : finrank ℝ W + n ≤ Fintype.card A * Fintype.card B) :
    ∃ y z : Seed A B, Apart W.subtype (range n) (line y) ∧
      (∀ p < n, ∀ x ∈ P, ∀ b, line y p (x,b) = line z p (x,b)) ∧
      (∀ x ∈ P, basisPoint x ∈ Submodule.span ℝ (dx z '' (Set.Iio n))) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥P ≤ Fintype.card (Fin n) from by simpa using hp)
  obtain ⟨y,hy,hi⟩ := Perturb.together f W hw
  let z : Seed A B := ((fun a => if a ∈ P then y.1.1 a else 0,y.1.2),y.2)
  refine ⟨y,z,hy,?_,?_⟩
  · intro p _ x hx b
    simp only [line,term,z,ite_eq_left hx]
  intro x hx
  obtain ⟨c,hc⟩ := (LinearMap.injective_iff_surjective.mp hi) (fun i : ↥P => basisPoint x i.val)
  have he : basisPoint x = ∑ i : ↥P, c i • dx z (f i).val := by
    funext a
    by_cases ha : a ∈ P
    · simpa only [Perturb.test,Fintype.linearCombination_apply,Finset.sum_apply,
        Pi.smul_apply,dx,z,ite_eq_left ha] using (congrFun hc ⟨a,ha⟩).symm
    · have hax : a ≠ x := ne_of_mem_of_not_mem hx ha |>.symm
      simp [Finset.sum_apply,dx,z,ha,basisPoint,hax]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_,(f i).isLt,rfl⟩))

end RankCompetition.TR05.Jet.Terminal.Net
