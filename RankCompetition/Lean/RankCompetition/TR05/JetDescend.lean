module

public import RankCompetition.TR05.JetFactor
public import RankCompetition.TR05.JetReindex

/-!
Iteration from any full partition to one double block and single ordinary terms.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {I K Q : Type} [Fintype I] [Fintype K] [Fintype Q] [DecidableEq K]
    {b : I → ℕ}

variable {r d : ℕ}

theorem has_large (h : Fintype.card I < ∑ i, b i) : ∃ i, 2 ≤ b i := by
  by_contra! h'
  have hc : ∑ i, b i ≤ ∑ _i : I, 1 :=
    sum_le_sum fun i _ => Nat.le_of_lt_succ (h' i)
  exact h.not_ge (by simpa using hc)

def Regular (A : Q → Finset K) (r : ℕ) : Prop :=
  ∃ x : Fin r → K → ℝ, ∀ v : Fin r → K → ℝ, ∑ j, marked A (x j) (v j) = 0 → v = 0

def Final (A : Q → Finset K) (r : ℕ) : Prop :=
  ∃ (J : Type) (_t : Fintype J) (w : J → ℕ), (∀ i, 0 < w i) ∧
    (∑ i, w i) = r ∧ Fintype.card J + 1 = r ∧ Attains A w (r * Fintype.card K - 1)

theorem descend (A : Q → Finset K) (e : K) (he : ∀ l, e ∈ A l)
    (ho : Regular A r) (n : ℕ) (hb : ∀ i, 0 < b i)
    (hsize : ∑ i, b i = r) (hn : Fintype.card I + 1 + n = r)
    (hd : d + n + 1 = r * Fintype.card K) (ha : Attains A b d) : Final A r := by
  induction n generalizing I d with
  | zero =>
    have h : d = r * Fintype.card K - 1 := by omega
    exact ⟨I,inferInstance,b,hb,hsize,hn,h ▸ ha⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,hy⟩ := reindex hsize (marked A) x hx
    have hh := raise_rank A hb (has_large (by omega)) (by rw [hsize];omega) ha hy
    obtain ⟨i,a,c,hs,hstep⟩ := split_step A e he hh
    exact ih (divided_pos hb) ((divided_sum hs).trans hsize)
      (by rw [added_card];omega) (by omega) hstep

end RankCompetition.TR05.Jet
