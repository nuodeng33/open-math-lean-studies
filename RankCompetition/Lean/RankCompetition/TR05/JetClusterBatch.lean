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

namespace RankCompetition.TR05.Jet.Cluster.Batches

structure Batch (I : Type) where
  src : I
  dst : I
  n : ℕ
  count : ℕ

variable {I E : Type} (B : E → Batch I) (f : Equiv.Perm I)

abbrev Copies := Σ e, Fin (B e).count

def plan : Plan I (Copies B) where
  src t := (B t.1).src
  n t := (B t.1).n
  f := f
  finalRow t := (B t.1).dst

variable [Fintype E]

def fromRow (i : I) (v : Batch I → ℕ) :=
  ∑ e, if (B e).src = i then (B e).count * v (B e) else 0

def toRow (i : I) (v : Batch I → ℕ) :=
  ∑ e, if (B e).dst = i ∧ 1 < (B e).n then (B e).count * v (B e) else 0

theorem from_sum (i : I) (v : Batch I → ℕ) :
    (∑ t ∈ (plan B f).own i, v (B t.1)) = fromRow B i v := by
  rw [Plan.own,sum_filter,Fintype.sum_sigma]
  simp only [plan,fromRow]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (B e).src = i <;> simp [h]

theorem to_sum (i : I) (v : Batch I → ℕ) :
    (∑ t ∈ (plan B f).last i, v (B t.1)) = toRow B i v := by
  rw [Plan.last,sum_filter,Fintype.sum_sigma]
  simp only [plan,toRow]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (B e).dst = i ∧ 1 < (B e).n
  · simp [h.1,h.2]
  rw [ite_eq_right h]
  exact sum_eq_zero fun _ _ => ite_eq_right h

theorem prior_set (i : I) : (plan B f).first i = (plan B f).own (f.symm i) := by
  ext t
  rw [Plan.first_iff,Plan.own_iff]
  exact f.eq_symm_apply.symm

theorem charge (i : I) :
    (plan B f).forward i + fromRow B (f.symm i) (fun z => z.n ^ 2) = (plan B f).prior i ^ 2 := by
  rw [← from_sum B f,← prior_set,Plan.forward,← sum_add_distrib,sq ((plan B f).prior i)]
  conv_rhs =>
    rhs
    rw [Plan.prior]
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have ht' : (plan B f).n t ≤ (plan B f).prior i :=
    single_le_sum (f:=(plan B f).n) (fun _ _ => Nat.zero_le _) ht
  change _ + (plan B f).n t ^ 2 = _
  rw [sq,← add_mul,Nat.sub_add_cancel ht']

theorem build {a b r : ℕ} (hd : ∀ i, f i ≠ i) (s c w d : I → ℕ)
    (ht : (∑ e, (B e).count * (B e).n) = r)
    (hf : (∑ e, (B e).count) < r)
    (hs : ∀ i, fromRow B i Batch.n = s i ∧
      fromRow B i (fun z => z.n ^ 2) = c i ∧
      toRow B i Batch.n = w i ∧ toRow B i (fun z => (z.n-1)^2) = d i)
    (hi : ∀ i, s i ≤ a ∧ s i + s (f.symm i) ≤ b ∧ w i ≤ a-s i ∧
      r-s i + s (f.symm i)^2 + d i ≤ (a-s i)*(b-s i) + c (f.symm i))
    (he : ∀ e, 0 < (B e).count → 0 < (B e).n ∧ s (B e).src + 1 ≤ a-s (f (B e).src)+(B e).n ∧
      (1 < (B e).n → (B e).dst ≠ (B e).src ∧ (B e).dst ≠ f (B e).src ∧
        (B e).n + s (f.symm (B e).dst) + s (B e).dst ≤ b)) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan I T), D.Ready a b r := by
  have h₀ (i : I) : (plan B f).size i = s i := (from_sum B f i Batch.n).trans (hs i).1
  have h₁ (i : I) : (plan B f).prior i = s (f.symm i) := by
    rw [Plan.prior,prior_set]
    exact h₀ _
  have h₂ (i : I) : (plan B f).inward i = d i :=
    (to_sum B f i (fun z => (z.n-1)^2)).trans (hs i).2.2.2
  refine ⟨Copies B,inferInstance,plan B f,?_⟩
  have hitem (t : Copies B) := he t.1 (Nat.zero_lt_of_lt t.2.isLt)
  constructor
  · exact fun t => (hitem t).1
  · rw [Fintype.sum_sigma]
    simpa only [plan,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using ht
  · simpa only [Copies,Fintype.card_sigma,Fintype.card_fin] using hf
  · exact hd
  · exact fun t h => ((hitem t).2.2 h).1
  · exact fun t h => ((hitem t).2.2 h).2.1
  · intro i
    rw [h₀]
    exact (hi i).1
  · intro i
    rw [h₀,h₁]
    exact (hi i).2.1
  · intro i t h
    rw [← ((plan B f).first_iff i t).mp h,h₀,h₁]
    change s (f.symm (f ((plan B f).src t))) + 1 ≤ _
    rw [f.symm_apply_apply]
    exact (hitem t).2.1
  · intro i
    rw [h₀]
    have hw : (plan B f).width i = w i := (to_sum B f i Batch.n).trans (hs i).2.2.1
    rw [hw]
    exact (hi i).2.2.1
  · intro i t h
    obtain ⟨rfl,hp⟩ := ((plan B f).last_iff i t).mp h
    rw [h₀,h₁]
    exact ((hitem t).2.2 hp).2.2
  intro i
  have hu := charge B f i
  rw [h₁,(hs (f.symm i)).2.1] at hu
  rw [h₀,h₂]
  have := (hi i).2.2.2
  omega

end RankCompetition.TR05.Jet.Cluster.Batches
