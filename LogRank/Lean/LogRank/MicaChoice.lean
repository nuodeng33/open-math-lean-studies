module

public import LogRank.MicaRise

/-! One common list for every time and every a posteriori direction, selected in fewer than N additions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}
variable {W : X → Matrix I H ℝ} {dir : X → I → ℝ} {p : Packet I}
    {old F G : T → Matrix I I ℝ} {τ : T → ℝ} {N : ℕ} {B₀ : ℝ} {z : Fin n → X}

theorem choose_list (hε : 0 < ε) (ho : Fixed old) (hd : Detects W dir)
    (ht : ∀ j, 0 < τ j) (ha : ∀ j, a^2 ≤ τ j)
    (hb : 0 < b) (hc : ceiling T d ε p < b) (hB : 2*b ≤ (N:ℝ)) :
    ∃ (n : ℕ) (z : Fin n → X) (F : T → Matrix I I ℝ),
      n < N ∧ Fits (slab W z a) τ F ∧ Resolves p dir d ε ((N:ℝ)*a^2) b τ old F := by
  have hN : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hB
  by_contra h
  have step (m : ℕ) (hm : m ≤ N) :
      ∃ (z : Fin m → X) (F : T → Matrix I I ℝ), Fits (slab W z a) τ F ∧
        (m:ℝ)*(b/(N:ℝ)) ≤ potential d ε p old F := by
    induction m with
    | zero =>
      let z : Fin 0 → X := Fin.elim0
      obtain ⟨F,hf⟩ := filters (slab W z a) ht
      exact ⟨z,F,hf,by rw [Nat.cast_zero,zero_mul]; exact potential_low hε ho hf _ _⟩
    | succ m ih =>
      obtain ⟨z,F,hf,hF⟩ := ih (by omega)
      have hh : ¬ Resolves p dir d ε ((N:ℝ)*a^2) b τ old F :=
        fun H => h ⟨m,z,F,hm,hf,H⟩
      obtain ⟨u,G,hg,hg'⟩ := rise hε ho hd hf ha hN hb.le hB hh
      refine ⟨Fin.cons u z,G,hg,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add hF le_rfl).trans hg'
  obtain ⟨z,F,hf,hF⟩ := step N le_rfl
  rw [mul_div_cancel₀ b hN.ne'] at hF
  exact hc.not_ge (hF.trans (potential_high hε ho hf p d))

theorem enough_steps (ht : ∀ j, 0 < τ j) (hR : 0 ≤ R) (b : ℝ) :
    ∃ (N : ℕ) (a : ℝ), 2*b ≤ (N:ℝ) ∧ (N:ℝ)*a^2 = R ∧ ∀ j, a^2 ≤ τ j := by
  obtain ⟨N,h⟩ := exists_nat_gt (max (2*b) (∑ j, R/τ j))
  have hb := (le_max_left _ _).trans h.le
  have hu := (le_max_right _ _).trans_lt h
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt
    (sum_nonneg fun j _ => div_nonneg hR (ht j).le) hu
  refine ⟨N,√(R/N),hb,?_,?_⟩
  · rw [sq_sqrt (div_nonneg hR hn.le),mul_div_cancel₀ R hn.ne']
  intro j
  have hh := (single_le_sum (fun i _ => div_nonneg hR (ht i).le) (mem_univ j)).trans hu.le
  rw [sq_sqrt (div_nonneg hR hn.le),div_le_iff₀ hn,mul_comm]
  exact (div_le_iff₀ (ht j)).mp hh

end LogRank.Mica
