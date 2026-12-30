module

public import LogRank.Mail
public import LogRank.ProbeProtocol

/-! Every first-message class lives in a box with at most b possible
letters per coordinate, since all Boolean tests are available in the reply. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Mail

open LogRankConjecture Finset Contexts.Probes
variable {a b n q : ℕ}

def lookup (n q : ℕ) (w : Word n q) (p : Probe n q) : Bool :=
  p.2 (w p.1)

theorem lookup_rank_le (n q : ℕ) : (commMatrix (lookup n q)).rank ≤ n*q := by
  let A : Matrix (Word n q) (Fin n × Fin q) ℝ :=
    Matrix.of fun w k => if w k.1 = k.2 then 1 else 0
  let B : Matrix (Fin n × Fin q) (Probe n q) ℝ :=
    Matrix.of fun k p => if k.1 = p.1 then commMatrix (lookup n q) (fun _ => k.2) p else 0
  have he : commMatrix (lookup n q) = A * B := by
    ext w p
    rw [Matrix.mul_apply,sum_eq_single_of_mem (p.1,w p.1) (mem_univ _)]
    · simp [A,B,commMatrix,lookup]
      rfl
    rintro ⟨i,j⟩ _ hh
    by_cases hi : i = p.1
    · subst i
      have h : w p.1 ≠ j := by rintro rfl; exact hh rfl
      simp [A,h]
    simp [B,hi]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (A.rank_le_card_width.trans (by simp))

theorem lookup_volume (h : Reply (lookup n q) a b) : q^n ≤ 2^a * b^n := by
  classical
  obtain ⟨first,second,answer,correct⟩ := h
  let U (k : Fin (2^a)) := univ.filter fun w => first w = k
  have size (k : Fin (2^a)) (i : Fin n) :
      ((U k).image fun w => w i).card ≤ b := by
    let S := (U k).image fun w => w i
    let v (u : ↥S → Bool) := Function.extend (@Subtype.val _ (· ∈ S)) u (fun _ => false)
    let enc (u : ↥S → Bool) := second k (i,v u)
    have hi : Function.Injective enc := by
      intro u t he
      funext j
      obtain ⟨w,hw,hj⟩ := mem_image.mp j.property
      have hk : first w = k := (mem_filter.mp hw).2
      have hv : v u (w i) = v t (w i) := by
        change lookup n q w (i,v u) = lookup n q w (i,v t)
        rw [← correct,← correct,hk]
        exact congrArg (answer w) he
      rw [hj] at hv
      simpa only [v,Subtype.val_injective.extend_apply] using hv
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin,S] using
      Fintype.card_le_of_injective enc hi
  have bound (k : Fin (2^a)) : (U k).card ≤ b^n := by
    let S (i : Fin n) := (U k).image fun w => w i
    let e (i : Fin n) : ↥(S i) ↪ Fin b :=
      Classical.choice (Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin,Fintype.card_coe]
        exact size k i))
    let code (w : ↥(U k)) := fun i => e i ⟨w.val i,mem_image_of_mem _ w.property⟩
    have hi : Function.Injective code := by
      intro v w hv
      exact Subtype.ext (funext fun i => congrArg Subtype.val ((e i).injective (congrFun hv i)))
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
      Fintype.card_le_of_injective code hi
  have ht := sum_le_card_nsmul univ (fun j => (U j).card) (b^n) (fun j _ => bound j)
  unfold U at ht
  rw [← card_eq_sum_card_fiberwise (f := first) (fun _ _ => mem_univ _)] at ht
  simpa [Word,Fintype.card_fun] using ht

theorem lookup_dichotomy (h : Reply (lookup n (2*n)) a b) : n ≤ a ∨ n ≤ b := by
  rcases le_or_gt n b with hb|hb
  · exact Or.inr hb
  left
  have h₁ := lookup_volume h
  rw [mul_pow] at h₁
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    (Nat.le_of_mul_le_mul_right (h₁.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb.le n))) (pow_pos (by omega : 0 < n) n))

end LogRank.Mail
