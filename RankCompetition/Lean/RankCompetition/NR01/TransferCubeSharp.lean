module

public import RankCompetition.NR01.TransferCubeKernel

/-! The simultaneous rank threshold and the signed factor
threshold both attain the polygon prediction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer

variable {n m : ℕ}

lemma strong_base (h : m = 2 ∨ m = 3) (hn : m ≤ n)
    {x : Fin n → ℕ} (hx : ∀ i, x i < m) : StrongFactors (lineDistance n x) m := by
  let F (i : Fin n) : Fin m := ⟨x i,hx i⟩
  let B (i : Fin n) (k : Fin m) : ℝ := if k = F i then 1 else 0
  let M := lineDistance n (fun k : Fin m => k.val)
  refine ⟨B,M.row,?_,?_,line_free h hn,?_⟩
  · intro i k
    unfold B
    split <;> norm_num
  · exact fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)
  intro i j
  simp [B,F,M,lineDistance,Matrix.row]

lemma strong_line (h : m = 2 ∨ m = 3) (hn : m ≤ n) (t : ℕ)
    (x : Fin n → ℕ) (hx : ∀ i, x i < m*2^t ∧ x i < n) :
    StrongFactors (lineDistance n x) (m+2*t) := by
  induction t generalizing x with
  | zero => simpa using strong_base h hn (x := x) (fun i => by simpa using (hx i).1)
  | succ t ih =>
    let c := min (m*2^(t+1)) n - 1
    have hc : c ≤ n := by unfold c;omega
    have hh (i) : x i ≤ c := by
      have := hx i
      unfold c
      omega
    have hf (i) : (mirror c ∘ x) i < m*2^t ∧ (mirror c ∘ x) i < n := by
      rw [Function.comp_apply]
      have h₀ := mirror_bound (hh i)
      have h₁ := hx i
      unfold c at h₀ ⊢
      rw [pow_succ,← mul_assoc] at h₀ h₁ ⊢
      omega
    have hw (i : Fin n) : 0 ≤ wave n c (2*x i) :=
      wave_nonneg (by omega) hc (Nat.mul_le_mul_left _ (hh i))
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine (ih _ hf).next _ _ ?_ ?_ (mirror_identity n c x)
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

theorem signed_upper (n : ℕ) (hn : 3 ≤ n) : SignedFactors (distance n) (prediction n) := by
  let k := Nat.clog 2 n
  have hk : 2 ≤ k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num;omega)
  have hp : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  let x := fun i : Fin n => i.val
  have he : distance n = lineDistance n x := by
    ext i j
    simp only [distance,lineDistance,Matrix.of_apply,Odd.Gon.ray,x,sub_mul]
  rw [he]
  have h₀ : 2^(k-1) = 2^(k-2)*2 := by
    rw [← pow_succ, show k-2+1=k-1 by omega]
  change SignedFactors _ (if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k)
  split
  next h =>
    rw [show 2*k-1 = 3+2*(k-2) by omega]
    exact (strong_line (Or.inr rfl) hn (k-2) x (fun i =>
      ⟨i.isLt.trans_le (by omega),i.isLt⟩)).signed
  next =>
    have h : 2^k = 2^(k-1)*2 := by
      rw [← pow_succ,show k-1+1=k by omega]
    rw [show 2*k = 2+2*(k-1) by omega]
    exact (strong_line (Or.inl rfl) (by omega) (k-1) x (fun i =>
      ⟨i.isLt.trans_le (by omega),i.isLt⟩)).signed

def JointSystem (n r : ℕ) :=
  ∃ F G : Fin n → Fin r → ℝ, Hollow F G ∧ 2*together F G ≤ r+3

theorem exact_signed (n : ℕ) (hn : 3 ≤ n) :
    IsLeast {r : ℕ | SignedFactors (distance n) r} (prediction n) :=
  ⟨signed_upper n hn,fun _ h => lower_signed_distance hn h⟩

theorem exact_joint (n : ℕ) (hn : 3 ≤ n) :
    IsLeast {r : ℕ | JointSystem n r} (prediction n) := by
  refine ⟨signed_joint (signed_upper n hn) distance_diag distance_positive (distance_rank n),?_⟩
  rintro r ⟨F,G,h,hs⟩
  exact h.lower hn hs

end RankCompetition.NR01.Transfer
