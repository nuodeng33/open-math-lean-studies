module

public import RankCompetition.NR01.SkewAngles

/-!
The sharp packing case forces equal successive angular gaps, including the wraparound gap. Rotation does not affect the recovered slack entries.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

variable {r n k : ℕ} {D : System (tan (theta n)) r}

theorem interval (hn : 3 ≤ n) (hm : D.Many (k+1)) :
    ∃ f : Fin (k+1) → ℝ, (∀ i, phase (f i) ∈ D.Image) ∧
      Monotone (fun i => f i - 2*(i.val:ℝ)*theta n) ∧
      f (Fin.last k) + 2*theta n ≤ f 0 + 2*π := by
  obtain ⟨f,hf⟩ := arrange hm
  refine ⟨f,fun i => (hf i).2.2,Fin.monotone_iff_le_succ.mpr ?_,?_⟩
  · intro i
    have he := gap hn (hf i.castSucc).2.2 (hf i.succ).2.2
      (f.strictMono Fin.castSucc_lt_succ)
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    linarith
  · have h0 : phase (f 0 + 2*π) ∈ D.Image := by rw [phase_full]; exact (hf _).2.2
    have he := gap hn (hf (Fin.last k)).2.2 h0
      (by linarith [(hf 0).1,(hf (Fin.last k)).2.1])
    linarith

theorem packing (hn : 3 ≤ n) (hm : D.Many k) : k ≤ n := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨f,_,hd,he⟩ := interval hn hm
    have hu := hd (Fin.zero_le (Fin.last k))
    simp only [Fin.val_zero,Fin.val_last,Nat.cast_zero,mul_zero,zero_mul,sub_zero] at hu
    have ht := full_turn (n:=n) (by omega)
    have hb : ((k+1 : ℕ) : ℝ) ≤ (n:ℝ) := by
      apply (mul_le_mul_iff_left₀ (positive_step (n:=n) (by omega))).mp
      push_cast
      linarith
    exact_mod_cast hb

theorem regular (hn : 3 ≤ n) (hm : D.Many n) :
    ∃ x : ℝ, ∀ i : Fin n, phase (x + ray i) ∈ D.Image := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨f,hf,hd,he⟩ := interval hn hm
    have ht := full_turn (n:=k+1) (by omega)
    push_cast at ht
    refine ⟨f 0,fun i => ?_⟩
    have hl := hd (Fin.zero_le i)
    have hu := hd (Fin.le_last i)
    simp only [Fin.val_zero,Fin.val_last,Nat.cast_zero,mul_zero,zero_mul,sub_zero] at hl hu
    rw [show f 0 + ray i = f i by unfold ray; linarith]
    exact hf i

theorem recover (hn : 3 ≤ n) (hm : D.Many n) : Factors (slack n) r := by
  obtain ⟨x,hx⟩ := regular hn hm
  refine System.of_outputs hn _ hx ?_
  intro i j
  change form _ (phase (x+ray i)) (phase (x+ray j)) =
    form _ (phase (ray i)) (phase (ray j))
  rw [form_phase,form_phase,add_sub_add_left_eq_sub]

end RankCompetition.NR01.Skew
