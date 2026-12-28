module

public import StructureCompetition.PencilSelection.Families

/-!
# Coefficientwise convergence of moving program spaces

ONE-DIRECTION-SHARED.md §§1–2 and THREE-SHARED.md §§2–3.
No upper cutoff is imposed on the polynomial sequences here.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def CoeffLimit (p : ℕ → ℝ[X]) (f : ℝ[X]) : Prop :=
  ∀ j : ℕ, Tendsto (fun n => (p n).coeff j) atTop (𝓝 (f.coeff j))

def Approaches (V : ℕ → Reg) (f : ℝ[X]) : Prop :=
  ∃ p, CoeffLimit p f ∧ ∀ᶠ n in atTop, p n ∈ V n

def tilted (t : ℝ) : ℝ[X] := X^4 + C t * X^3

abbrev drift (t : ℝ) : Reg := augment first (tilted t)

def NormalPrefix (P : Prefix) (V : ℕ → Reg) : Prop :=
  ∃ (τ : ℕ → ℝ) (H T : ℕ → ℝ[X]), Tendsto τ atTop (𝓝 0) ∧
    CoeffLimit H P.H ∧ CoeffLimit T P.T ∧ ∀ᶠ n in atTop,
    H n ∈ drift (τ n) * drift (τ n) ∧
    T n ∈ augment (drift (τ n)) (H n) * augment (drift (τ n)) (H n) ∧
    V n = augment (augment (drift (τ n)) (H n)) (T n)

variable {p q : ℕ → ℝ[X]} {f g : ℝ[X]} {a : ℕ → ℝ} {b : ℝ}

theorem limit_const (f : ℝ[X]) : CoeffLimit (fun _ => f) f :=
  fun _ => tendsto_const_nhds

theorem CoeffLimit.congr (h : CoeffLimit p f) (he : p =ᶠ[atTop] q) : CoeffLimit q f :=
  fun j => (h j).congr' (he.mono fun _ heq => congrArg (fun x => x.coeff j) heq)

theorem CoeffLimit.unique (h : CoeffLimit p f) (h' : CoeffLimit p g) : f = g := by
  ext j
  exact tendsto_nhds_unique (h j) (h' j)

theorem CoeffLimit.eventually_ne (h : CoeffLimit p f) (h' : CoeffLimit q g) (hne : f ≠ g) :
    ∀ᶠ n in atTop, p n ≠ q n := by
  have hc : ¬∀ j : ℕ, f.coeff j = g.coeff j := by
    intro hc
    apply hne
    ext j
    exact hc j
  obtain ⟨j,hj⟩ := not_forall.mp hc
  have hz := ((h j).sub (h' j)).eventually_ne (sub_ne_zero.mpr hj)
  filter_upwards [hz] with n hn he
  exact hn (by simp [he])

theorem CoeffLimit.comp (h : CoeffLimit p f) {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop) :
    CoeffLimit (p ∘ φ) f := fun j => (h j).comp ht

theorem CoeffLimit.add (h : CoeffLimit p f) (h' : CoeffLimit q g) :
    CoeffLimit (fun n => p n + q n) (f+g) := by
  intro j
  simp only [coeff_add]
  exact (h j).add (h' j)

theorem CoeffLimit.sub (h : CoeffLimit p f) (h' : CoeffLimit q g) :
    CoeffLimit (fun n => p n - q n) (f-g) := by
  intro j
  simp only [coeff_sub]
  exact (h j).sub (h' j)

theorem CoeffLimit.neg (h : CoeffLimit p f) : CoeffLimit (fun n => -p n) (-f) := by
  intro j
  simp only [coeff_neg]
  exact (h j).neg

theorem CoeffLimit.mul (h : CoeffLimit p f) (h' : CoeffLimit q g) :
    CoeffLimit (fun n => p n * q n) (f*g) := by
  intro j
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun i _ => (h i.1).mul (h' i.2)

theorem CoeffLimit.smul (h : CoeffLimit p f) (ha : Tendsto a atTop (𝓝 b)) :
    CoeffLimit (fun n => a n • p n) (b • f) := by
  intro j
  simp only [smul_eq_C_mul,coeff_C_mul]
  exact ha.mul (h j)

theorem CoeffLimit.C_mul (h : CoeffLimit p f) (ha : Tendsto a atTop (𝓝 b)) :
    CoeffLimit (fun n => C (a n) * p n) (C b * f) := by
  simpa only [smul_eq_C_mul] using h.smul ha

theorem limit_C (ha : Tendsto a atTop (𝓝 b)) : CoeffLimit (fun n => C (a n)) (C b) := by
  simpa only [mul_one] using (limit_const 1).C_mul ha

theorem limit_tilted (ha : Tendsto a atTop (𝓝 0)) :
    CoeffLimit (fun n => tilted (a n)) (X^4) := by
  simpa only [tilted,map_zero,zero_mul,add_zero] using
    (limit_const (X^4)).add ((limit_const (X^3)).C_mul ha)

end
end StructureCompetition.PencilSelection
