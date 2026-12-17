module

public import MAISO2GameLimit
public import MAISO2Binary

@[expose] public section
open MAIS.O2.Radius MAIS.O2.Sparse Set MeasureTheory Filter
open scoped Classical Topology
namespace IndependentCPT
noncomputable section
variable {V G : Type} [Fintype V] [Fintype G]

def flip (i : V) : (V → Bool) ≃ (V → Bool) :=
  let f := fun y : V → Bool => fun k => if k = i then !(y k) else y k
  have hh : Function.Involutive f := by
    intro y
    funext k
    by_cases he : k = i <;> simp [f,he]
  ⟨f,f,hh,hh⟩

theorem sum_factor (p : ℝ) (f : Bool → Bool) (a : Bool) :
    factor p f a + factor p f (!a) = 1 := by
  cases a <;> cases h : f true <;> cases g : f false <;> norm_num [factor,h,g]

variable {pa : G → V → Finset V} {i : G}

def mass (pa : G → V → Finset V) (i : G)
    (x : Table (Rows pa i)) (f : Profile V) (y : V → Bool) (k : V) :=
  factor (x.val ⟨k,fun j => y j⟩) (f k) (y k)

omit [Fintype G] [Fintype V] in
theorem nonneg (x : Table (Rows pa i)) (f : Profile V) (y : V → Bool) (k : V) :
    0 ≤ mass pa i x f y k := by
  have h0 : 0 ≤ x.val ⟨k,fun j => y j⟩ := x.property.1 _
  have h1 : x.val ⟨k,fun j => y j⟩ ≤ 1 := x.property.2 _
  unfold mass factor
  split_ifs <;> linarith

theorem normalize {rank : V → ℕ} (h : ∀ k, ∀ j ∈ pa i k, rank j < rank k)
    (x : Table (Rows pa i)) (f : Profile V) :
    (∑ y : V → Bool, ∏ k, mass pa i x f y k) = 1 := by
  let t := fun (s : Finset V) (y : V → Bool) => ∏ k ∈ s, mass pa i x f y k
  have step (s : Finset V) :
      (2:ℝ)^s.card * (∑ y, t s y) = 2^Fintype.card V := by
    induction s using Finset.strongInductionOn
    · rename_i s ih
      rcases s.eq_empty_or_nonempty with he | hn
      · simp [he,t]
      obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image s rank hn
      have per (y : V → Bool) : t s y + t s (flip k y) = t (s.erase k) y := by
        have ff (j : V) (hj : j ≠ k) : flip k y j = y j := if_neg hj
        have hp (l : V) (hl : l ∈ s) :
            (fun j : ↥(pa i l) => flip k y j) = fun j : ↥(pa i l) => y j := by
          funext j
          exact ff j (fun e => (ne_of_lt ((h l j j.property).trans_le (hmax l hl))) (congrArg rank e))
        have ht : t (s.erase k) (flip k y) = t (s.erase k) y := by
          apply Finset.prod_congr rfl
          intro l hl
          obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hl
          unfold mass
          rw [ff l hne,hp l hs]
        have hj : mass pa i x f y k + mass pa i x f (flip k y) k = 1 := by
          unfold mass
          rw [hp k hk,show flip k y k = !(y k) from if_pos rfl]
          exact sum_factor _ _ _
        have decomp (z : V → Bool) : t s z = mass pa i x f z k * t (s.erase k) z :=
          (Finset.mul_prod_erase s _ hk).symm
        rw [decomp y,decomp (flip k y),ht,←add_mul,hj,one_mul]
      have hs : 2 * (∑ y, t s y) = ∑ y, t (s.erase k) y := by
        calc
          _ = (∑ y, t s y) + ∑ y, t s (flip k y) := by rw [Equiv.sum_comp (flip k) (t s),two_mul]
          _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => per y
      rw [← Finset.card_erase_add_one hk,pow_succ,mul_assoc,hs]
      exact ih _ (Finset.erase_ssubset hk)
  have hc := step Finset.univ
  rw [Finset.card_univ] at hc
  exact mul_left_cancel₀ (show (2:ℝ)^Fintype.card V ≠ 0 by positivity)
    (hc.trans (mul_one _).symm)

variable {B : Type} [Fintype B]

omit [Fintype B] in
theorem normalized_DAG (pa : G → V → Finset V) (obs : B → Finset V)
    (u : (V → Bool) → Bool → ℝ)
    (hrank : ∀ i, ∃ rank : V → ℕ, ∀ k, ∀ j ∈ pa i k, rank j < rank k)
    (hu : ∀ y, |u y true - u y false| ≤ 1)
    (N : Family (Rows pa)) : normalized N (binary pa obs u) := by
  intro i x _ b f
  obtain ⟨rank,h⟩ := hrank i
  let p := fun y : V → Bool => ∏ k, mass pa i x f y k
  have hn (y) : 0 ≤ p y := Finset.prod_nonneg fun k _ => nonneg x f y k
  unfold binary
  refine le_trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ (normalize (rank:=rank) h x f).le
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_eq_single_of_mem (fun j : ↥(obs b) => y j) (Finset.mem_univ _)]
  · rw [if_pos rfl,abs_mul]
    change |u y true - u y false| * |p y| ≤ p y
    rw [abs_of_nonneg (hn y)]
    exact mul_le_of_le_one_left (hn y) (hu y)
  · intro j _ hj
    rw [if_neg (Ne.symm hj),abs_zero]
#print axioms normalize
#print axioms normalized_DAG
end
end IndependentCPT
