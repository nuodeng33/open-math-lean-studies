module

public import RankCompetition.NR01.TransferSymmetric
public import RankCompetition.NR01.Fold

/-! Reflect a consecutive string of angles into one of half the
length, with a common translation removed after the reflection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer

variable {V : Type*} {n m r : ℕ}

def lineDistance (n : ℕ) (x : V → ℕ) : Matrix V V ℝ :=
  Matrix.of fun i j => 1 - cos ((2*(x i:ℝ)-2*(x j:ℝ))*theta n)

def mirror (c i : ℕ) := fold c (2*i) / 2

lemma mirror_eq (c i : ℕ) : fold c (2*i) = 2*mirror c i + c%2 := by
  unfold mirror fold
  omega

lemma mirror_bound {i c : ℕ} (hi : i ≤ c) : 2*mirror c i ≤ c := by
  have he := fold_bound (x := 2*i) (c := c) (by omega)
  have hh := mirror_eq c i
  omega

lemma mirror_identity (n c : ℕ) (x : V → ℕ) (i j : V) :
    lineDistance n x i j =
      2 * left n c (2*x i) * right n c (2*x j) +
      (2 * right n c (2*x i) * left n c (2*x j) + lineDistance n (mirror c ∘ x) i j) := by
  have he := reflect_identity n c (2*x i) (2*x j)
  unfold entry at he
  rw [mirror_eq,mirror_eq] at he
  push_cast at he
  rw [add_sub_add_right_eq_sub] at he
  simp only [lineDistance,Matrix.of_apply,Function.comp_apply]
  linarith only [he]

lemma mirror_step (hn : 0 < n) {c} (hc : c ≤ n) {x : V → ℕ} (hx : ∀ i, x i ≤ c)
    (h : SymmetricFactors (lineDistance n (mirror c ∘ x)) r) :
    SymmetricFactors (lineDistance n x) (r+2) := by
  have hw (i : V) : 0 ≤ wave n c (2*x i) :=
    wave_nonneg hn hc (Nat.mul_le_mul_left _ (hx i))
  refine h.add_pair _ _ ?_ ?_ (mirror_identity n c x)
  · intro i
    unfold left
    split
    · exact hw i
    exact le_rfl
  intro i
  unfold right
  split
  · exact le_rfl
  exact hw i

lemma line_base (n : ℕ) {x : V → ℕ} (hx : ∀ i, x i < m) :
    SymmetricFactors (lineDistance n x) m := by
  let F (i : V) : Fin m := ⟨x i,hx i⟩
  let B (i : V) (k : Fin m) : ℝ := if k = F i then 1 else 0
  let M := lineDistance n (fun k : Fin m => k.val)
  refine ⟨B,M.row,?_,?_,?_,?_⟩
  · intro i k
    unfold B
    split <;> norm_num
  · intro i j
    change 1 - cos ((2*(i.val:ℝ)-2*j.val)*theta n) =
      1 - cos ((2*(j.val:ℝ)-2*i.val)*theta n)
    rw [← neg_sub (2*(j.val:ℝ)) (2*(i.val:ℝ)),neg_mul,cos_neg]
  · intro i j
    exact sub_nonneg.mpr (Real.cos_le_one _)
  intro i j
  simp [B,F,M,lineDistance,Matrix.row]

theorem line_upper (hn : 0 < n) (t : ℕ) (x : V → ℕ)
    (hx : ∀ i, x i < m*2^t ∧ x i < n) :
    SymmetricFactors (lineDistance n x) (m+2*t) := by
  induction t generalizing x with
  | zero => simpa using line_base n (m := m) (x := x) (fun i => by simpa using (hx i).1)
  | succ t ih =>
    let c := min (m*2^(t+1)) n - 1
    have hc : c ≤ n := by unfold c;omega
    have hh (i) : x i ≤ c := by
      have := hx i
      unfold c
      omega
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply mirror_step hn hc hh
    apply ih
    intro i
    rw [Function.comp_apply]
    have h₀ := mirror_bound (hh i)
    have h₁ := hx i
    unfold c at h₀ ⊢
    rw [pow_succ,← mul_assoc] at h₀ h₁ ⊢
    omega

end RankCompetition.NR01.Transfer
