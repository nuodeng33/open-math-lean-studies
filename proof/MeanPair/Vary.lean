module

public import MeanPair.FirstLift
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Analysis.Normed.Module.Basic

/-! MEAN-PAIR. Removing one algebraic exceptional value at a time by varying ordinary coefficient lines. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

abbrev Grid := (Fin 17 → ℝ) × (Fin 13 → ℝ)

def point (M D : ℝ[X]) : Grid := (vec 16 M,vec 12 D)

def locus (m n : ℕ) := closure (joint 16 12 (route m n))

def jointA := joint 16 12 Pair

def move (p q : ℝ[X]) (t : ℝ) := p + t • q

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

lemma move_cap (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (t : ℝ) :
    (move p q t).natDegree ≤ n :=
  (natDegree_add_le ..).trans (max_le hp ((natDegree_smul_le ..).trans hq))

lemma move_center (hp : Centered n p) (hq : q.natDegree < n-1) (t : ℝ) :
    Centered n (move p q t) :=
  hp.plus ((natDegree_smul_le ..).trans_lt hq)

lemma move_coeff (p q : ℝ[X]) (t : ℝ) (i : ℕ) :
    (move p q t).coeff i = p.coeff i + t*q.coeff i := by
  rw [move,coeff_add,smul_eq_C_mul,coeff_C_mul]

lemma move_cont (p q : ℝ[X]) (n : ℕ) : Continuous (fun t => vec n (move p q t)) := by
  apply continuous_pi
  intro i
  simp only [vec,move_coeff]
  fun_prop

lemma move_limit (p q : ℝ[X]) (n : ℕ) :
    Tendsto (fun t => vec n (move p q t)) (𝓝[≠] (0:ℝ)) (𝓝 (vec n p)) := by
  simpa only [ContinuousWithinAt,move,zero_smul,add_zero] using (move_cont p q n).continuousWithinAt
    (x := 0) (s := {0}ᶜ)

lemma remove_one (a : ℝ) : ∀ᶠ t in 𝓝[≠] (0:ℝ), a+t ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ha,zero_add]
    exact ht
  have h : ContinuousAt (fun t : ℝ => a+t) 0 := by fun_prop
  exact (h.eventually_ne (show a+0 ≠ 0 by rwa [add_zero])).filter_mono nhdsWithin_le_nhds

lemma move_locus (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), point (move M p t) (move D q t) ∈ locus m n) :
    point M D ∈ locus m n :=
  isClosed_closure.mem_of_tendsto ((move_limit M p 16).prodMk_nhds (move_limit D q 12)) h

end
end MultiplicationBudget.MeanPair
