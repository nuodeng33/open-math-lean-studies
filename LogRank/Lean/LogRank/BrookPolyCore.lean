module

public import LogRank.BrookBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem Within.mono (hf : Within k F) (h : k ≤ d) : Within d F := by
  induction hf with
  | form hn hu => exact .form (hn.trans h) hu
  | add _ _ ih ig => exact .add ih ig

theorem Within.zero (k : ℕ) : Within k (0 : FieldOf I) :=
  .form le_rfl (Form.zero k)

theorem Within.const (k : ℕ) (c : ℝ) : Within k (fun _ : I → ℂ => (c:ℂ)) := by
  refine .form (Nat.zero_le _) ⟨fun _ => c,?_⟩
  funext g
  simp [poly,Fast.mono]

theorem Within.one (k : ℕ) : Within k (1 : FieldOf I) := by
  change Within k (fun _ : I → ℂ => (1:ℂ))
  simpa only [Complex.ofReal_one] using (Within.const (I := I) k 1)

theorem Within.var (i : I) : Within 1 (variableAt i) := by
  refine .form (n := 1) le_rfl ⟨fun y => if y 0 = i then 1 else 0,?_⟩
  funext g
  rw [poly_cons]
  simp [poly,Fast.mono,variableAt,apply_ite]

theorem Within.smul (hf : Within k F) (c : ℝ) : Within k ((c:ℂ) • F) := by
  induction hf with
  | form hn hu => exact .form hn (hu.scale c)
  | add _ _ ih ig => rw [smul_add]; exact .add ih ig

theorem Within.neg (hf : Within k F) : Within k (-F) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] using hf.smul (-1)

theorem Within.sub (hf : Within k F) (hg : Within k G) : Within k (F-G) := by
  rw [sub_eq_add_neg]
  exact .add hf hg.neg

theorem Within.mul (hf : Within k F) (hg : Within m G) : Within (k+m) (F*G) := by
  induction hf with
  | form hn hu =>
    induction hg with
    | form hm hv => exact .form (Nat.add_le_add hn hm) (hu.mul hv)
    | add _ _ ih ig => rw [mul_add]; exact .add ih ig
  | add _ _ ih ig => rw [add_mul]; exact .add ih ig

theorem Within.sum (s : Finset J) {X : J → FieldOf I} (hx : ∀ j ∈ s, Within k (X j)) :
    Within k (∑ j ∈ s, X j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero k
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact .add (hx j (mem_insert_self _ _))
      (ih (fun a ha => hx a (mem_insert_of_mem ha)))

theorem Within.decompose (hf : Within k F) :
    ∃ X : ℕ → FieldOf I, (∀ n, Form n (X n)) ∧ F = ∑ n ∈ range (k+1), X n := by
  induction hf with
  | @form n F hn hu =>
    refine ⟨fun j => if j = n then F else 0,fun j => ?_,?_⟩
    · dsimp only
      split
      · next h => subst j; exact hu
      exact Form.zero _
    simp [hn]
  | add _ _ ih ig =>
    obtain ⟨X,hx,rfl⟩ := ih
    obtain ⟨Y,hy,rfl⟩ := ig
    exact ⟨X+Y,fun j => (hx j).add (hy j),by simp only [Pi.add_apply,sum_add_distrib]⟩

end LogRank.Square.Fast.Brook
