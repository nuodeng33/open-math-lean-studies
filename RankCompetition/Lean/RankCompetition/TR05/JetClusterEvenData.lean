module

public import RankCompetition.TR05.JetClusterData

/-!
Describe finitely many types of blocks with arbitrary multiplicities.
The charge from primary shifts is the prior row size squared less its
sum of squared block lengths.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.Even

def nextRow : Fin 5 → Fin 5 := ![1,2,3,4,0]
def prevRow : Fin 5 → Fin 5 := ![4,0,1,2,3]

def cycle : Equiv.Perm (Fin 5) :=
  ⟨nextRow,prevRow,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

structure Batch where
  src : Fin 5
  dst : Fin 5
  n : ℕ
  count : ℕ

variable {E : Type} (B : E → Batch)

abbrev Copies := Σ e, Fin (B e).count

def plan : Plan (Fin 5) (Copies B) where
  src t := (B t.1).src
  n t := (B t.1).n
  f := cycle
  finalRow t := (B t.1).dst

variable [Fintype E]

def fromRow (i : Fin 5) (v : Batch → ℕ) :=
  ∑ e, if (B e).src = i then (B e).count * v (B e) else 0

def toRow (i : Fin 5) (v : Batch → ℕ) :=
  ∑ e, if (B e).dst = i ∧ 1 < (B e).n then (B e).count * v (B e) else 0

theorem from_sum (i : Fin 5) (v : Batch → ℕ) :
    (∑ t ∈ (plan B).own i, v (B t.1)) = fromRow B i v := by
  rw [Plan.own,sum_filter,Fintype.sum_sigma]
  simp only [plan,fromRow]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (B e).src = i <;> simp [h]

theorem to_sum (i : Fin 5) (v : Batch → ℕ) :
    (∑ t ∈ (plan B).last i, v (B t.1)) = toRow B i v := by
  rw [Plan.last,sum_filter,Fintype.sum_sigma]
  simp only [plan,toRow]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (B e).dst = i ∧ 1 < (B e).n
  · simp [h.1,h.2]
  rw [ite_eq_right h]
  exact sum_eq_zero fun _ _ => ite_eq_right h

theorem prior_set (i : Fin 5) : (plan B).first i = (plan B).own (prevRow i) := by
  ext t
  rw [Plan.first_iff,Plan.own_iff]
  exact cycle.eq_symm_apply.symm

theorem charge (i : Fin 5) :
    (plan B).forward i + fromRow B (prevRow i) (fun z => z.n ^ 2) = (plan B).prior i ^ 2 := by
  rw [← from_sum,← prior_set,Plan.forward,← sum_add_distrib,sq ((plan B).prior i)]
  conv_rhs =>
    rhs
    rw [Plan.prior]
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have ht' : (plan B).n t ≤ (plan B).prior i :=
    single_le_sum (f:=(plan B).n) (fun _ _ => Nat.zero_le _) ht
  change _ + (plan B).n t ^ 2 = _
  rw [sq,← add_mul,Nat.sub_add_cancel ht']

theorem build {a b r : ℕ} (s c w d : Fin 5 → ℕ)
    (ht : (∑ e, (B e).count * (B e).n) = r)
    (hf : (∑ e, (B e).count) < r)
    (hs : ∀ i, fromRow B i Batch.n = s i ∧
      fromRow B i (fun z => z.n ^ 2) = c i ∧
      toRow B i Batch.n = w i ∧ toRow B i (fun z => (z.n-1)^2) = d i)
    (hi : ∀ i, s i ≤ a ∧ s i + s (prevRow i) ≤ b ∧ w i ≤ a-s i ∧
      r-s i + s (prevRow i)^2 + d i ≤ (a-s i)*(b-s i) + c (prevRow i))
    (he : ∀ e, 0 < (B e).n ∧ s (B e).src + 1 ≤ a-s (nextRow (B e).src)+(B e).n ∧
      (1 < (B e).n → (B e).dst ≠ (B e).src ∧ (B e).dst ≠ nextRow (B e).src ∧
        (B e).n + s (prevRow (B e).dst) + s (B e).dst ≤ b)) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin 5) T), D.Ready a b r := by
  have h₀ (i : Fin 5) : (plan B).size i = s i := (from_sum B i Batch.n).trans (hs i).1
  have h₁ (i : Fin 5) : (plan B).prior i = s (prevRow i) := by
    rw [Plan.prior,prior_set]
    exact h₀ _
  have h₂ (i : Fin 5) : (plan B).inward i = d i :=
    (to_sum B i (fun z => (z.n-1)^2)).trans (hs i).2.2.2
  refine ⟨Copies B,inferInstance,plan B,?_⟩
  constructor
  · exact fun t => (he t.1).1
  · rw [Fintype.sum_sigma]
    simpa only [plan,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using ht
  · simpa only [Copies,Fintype.card_sigma,Fintype.card_fin] using hf
  · exact (show ∀ i, nextRow i ≠ i by decide)
  · exact fun t h => ((he t.1).2.2 h).1
  · exact fun t h => ((he t.1).2.2 h).2.1
  · intro i
    rw [h₀]
    exact (hi i).1
  · intro i
    rw [h₀,h₁]
    exact (hi i).2.1
  · intro i t h
    rw [← ((plan B).first_iff i t).mp h,h₀,h₁]
    change s (cycle.symm (cycle ((plan B).src t))) + 1 ≤ _
    rw [cycle.symm_apply_apply]
    exact (he t.1).2.1
  · intro i
    rw [h₀]
    have hw : (plan B).width i = w i := (to_sum B i Batch.n).trans (hs i).2.2.1
    rw [hw]
    exact (hi i).2.2.1
  · intro i t h
    obtain ⟨rfl,hp⟩ := ((plan B).last_iff i t).mp h
    rw [h₀,h₁]
    exact ((he t.1).2.2 hp).2.2
  intro i
  have hu := charge B i
  rw [h₁,(hs (prevRow i)).2.1] at hu
  rw [h₀,h₂]
  have := (hi i).2.2.2
  omega

end RankCompetition.TR05.Jet.Cluster.Even
