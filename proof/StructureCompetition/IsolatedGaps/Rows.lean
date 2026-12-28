module

public import StructureCompetition.IsolatedGaps.JointImage
public import StructureCompetition.SemiGeometry.Parameters

/-! Polynomial dependence of coefficient maps on arbitrary real parameter spaces. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def Rows (p : E → ℝ[X]) := ∀ j, IsPoly (fun x => (p x).coeff j)

namespace Rows

variable {p q : E → ℝ[X]} {a b : E → ℝ}

lemma fixed (p : ℝ[X]) : Rows (fun _ : E => p) := fun _ => .const _

lemma add (hp : Rows p) (hq : Rows q) : Rows (fun x => p x + q x) := by
  intro j
  simp only [coeff_add]
  exact (hp _).add (hq _)

lemma sub (hp : Rows p) (hq : Rows q) : Rows (fun x => p x - q x) := by
  intro j
  simp only [coeff_sub]
  exact (hp _).sub (hq _)

lemma mul (hp : Rows p) (hq : Rows q) : Rows (fun x => p x * q x) := by
  intro j
  simp only [coeff_mul]
  exact IsPoly.sum _ (fun i _ => (hp i.1).mul (hq i.2))

lemma scale (hp : Rows p) (ha : IsPoly a) : Rows (fun x => C (a x) * p x) := by
  intro j
  simp only [coeff_C_mul]
  exact ha.mul (hp _)

lemma pow (hp : Rows p) (n : ℕ) : Rows (fun x => p x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using fixed (E := E) 1
  | succ n ih => simp only [pow_succ];exact ih.mul hp

lemma scalar (ha : IsPoly a) : Rows (fun x => C (a x)) := by
  simpa only [mul_one] using (fixed 1).scale ha

lemma sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ[X]} (hf : ∀ i ∈ s, Rows (f i)) :
    Rows (fun x => ∑ i ∈ s, f i x) := by
  intro j
  simp only [finsetSum_coeff]
  exact IsPoly.sum _ (fun i hi => hf i hi j)

lemma trimmed (d : ℕ) (hg : Rows q) (hp : Rows p) : Rows (fun x => trim d (q x) (p x)) := by
  simp only [trim,smul_eq_C_mul]
  exact hp.sub (hg.scale (hp d))

lemma early (hp : Rows p) : Rows (fun x => clearEarly (p x)) :=
  hp.sub (((((fixed (X^4)).scale (hp 4)).add ((fixed (X^2)).scale (hp 2))).add
    ((fixed X).scale (hp 1))).add (scalar (hp 0)))

lemma head (l : Level) (ha : IsPoly a) (hb : IsPoly b) :
    Rows (fun x => header l (a x) (b x)) :=
  ((fixed (X^l.degree)).add ((fixed _).scale ha)).add ((fixed _).scale hb)

lemma square_sum (l : Level) (hp : Rows p) : IsPoly (fun x => normSq l (p x)) :=
  IsPoly.sum _ (fun i _ => (hp i).pow 2)

lemma radius_poly (l : Level) (σ : Side) (ha : IsPoly a) (hp : Rows p) :
    IsPoly (fun x => radius l σ (a x) (p x)) :=
  square_sum l (hp.sub ((fixed _).scale ((IsPoly.const _).mul ((IsPoly.const _).sub ha))))

end Rows

end

end StructureCompetition.IsolatedGaps
