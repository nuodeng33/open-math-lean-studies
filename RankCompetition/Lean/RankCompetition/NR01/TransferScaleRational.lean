module

public import RankCompetition.NR01.TransferScaleKernel
import Mathlib.Topology.Instances.Real.Lemmas

/-! Basic real arithmetic and approximation over the coefficient
field for an arbitrary positive order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial Filter Topology
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower

variable {n d : ℕ} {x y : ℝ}

abbrev RationalAt (n : ℕ) (x : ℝ) := Defined n 1 x

lemma rational_rat (q : ℚ) : RationalAt n (q:ℝ) := by
  have he : (q.num : ℂ) = ((q:ℝ):ℂ) * (q.den:ℂ) := by
    rw [Complex.ofReal_ratCast,Rat.cast_def]
    exact (div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)).symm
  refine ⟨(q:ℝ),C q.num,C (q.den:ℤ),?_,?_,?_⟩
  · simpa using he
  · simpa using he
  simp [q.den_ne_zero]

lemma rational_zero (n : ℕ) : RationalAt n 0 := by simpa using rational_rat (n := n) 0

lemma rational_one (n : ℕ) : RationalAt n 1 := by simpa using rational_rat (n := n) 1

lemma rational_div (hn : 0 < n) (hx : RationalAt n x) (hy : RationalAt n y) :
    RationalAt n (x/y) := by
  by_cases he : y = 0
  · rw [he,div_zero]
    exact rational_zero _
  apply Defined.cancel hn (Nat.coprime_one_left _) _ hy he
  rwa [div_mul_cancel₀ _ he]

abbrev Profile (d : ℕ) := Fin d → ℝ

def Over (n : ℕ) (x : Profile d) := ∀ i, RationalAt n (x i)

lemma Over.sub {x y : Profile d} (hx : Over n x) (hy : Over n y) : Over n (x-y) :=
  fun i => (hx i).sub (hy i)

lemma Over.scale {x : Profile d} (hx : Over n x) {a : ℝ} (ha : RationalAt n a) :
    Over n (a • x) := fun i => ha.mul (hx i)

lemma over_zero (n d : ℕ) : Over n (0 : Profile d) := fun _ => rational_zero _

lemma over_unit (n : ℕ) (i : Fin d) : Over n (Pi.single i 1 : Profile d) := by
  intro j
  by_cases he : j = i
  · subst j
    simpa using rational_one n
  simpa [Pi.single_eq_of_ne he] using rational_zero n

lemma dense_over (n : ℕ) (x : Profile d) :
    ∃ y : ℕ → Profile d, (∀ m, Over n (y m)) ∧ Tendsto y atTop (𝓝 x) := by
  have hs (i : Fin d) : ∃ y : ℕ → ℚ, Tendsto (fun m => (y m:ℝ)) atTop (𝓝 (x i)) :=
    by
      obtain ⟨u,_,_,hu⟩ := Real.exists_seq_rat_strictMono_tendsto (x i)
      exact ⟨u,hu⟩
  choose y hy using hs
  exact ⟨fun m i => (y i m:ℝ),fun _ _ => rational_rat _,tendsto_pi_nhds.mpr hy⟩

end RankCompetition.NR01.Transfer.Scale
