module

public import LogRank.RelativeMenus

/-! Operations on probability distributions indexed by words.
We will average out one side of a paired bit at a time. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

def fair (I : Type) [Fintype I] (_ : I) : ℝ := 1/(Fintype.card I:ℝ)

theorem fair_mass (I : Type) [Fintype I] [Nonempty I] : Mass (fair I) := by
  refine ⟨fun _ => by unfold fair; positivity,?_⟩
  simp only [fair,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem uniform (g : I → ℝ) : avg (fair I) g = Signal.avg g := by
  simp only [avg,fair,Signal.avg,← mul_sum,div_eq_inv_mul,mul_one]

theorem avg_swap (u : I → ℝ) (v : J → ℝ) (g : I → J → ℝ) :
    avg u (fun i => avg v (g i)) = avg v (fun j => avg u fun i => g i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem avg_bit (g : Bool → ℝ) :
    avg (fair Bool) g = (g false + g true)/2 := by
  simp only [uniform,Signal.avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  ring

theorem avg_head (g : Bits (d+1) → ℝ) :
    avg (fair _) g = avg (fair Bool) fun i =>
      avg (fair (Bits d)) fun x => g (Fin.cons i x) := by
  simp only [uniform]
  rw [Grid.avg_cons g]
  exact Grid.avg_comm _

omit [Fintype X] in
theorem mix_head (P : Bits (d+1) → X → ℝ) :
    mix (fair _) P = mix (fair Bool) (fun i =>
      mix (fair (Bits d)) fun x => P (Fin.cons i x)) := by
  ext j
  exact avg_head fun x => P x j

omit [Fintype X] in
theorem mix_tail (P : Bits (d+1) → X → ℝ) :
    mix (fair _) P = mix (fair (Bits d)) (fun x =>
      mix (fair Bool) fun i => P (Fin.cons i x)) := by
  rw [mix_head]
  ext j
  exact avg_swap _ _ fun i x => P (Fin.cons i x) j

theorem mix_left (w : I → ℝ) (P : I → X → ℝ) (q : Y → ℝ) :
    pair F (mix w P) q = avg w (fun i => pair F (P i) q) :=
  avg_of_mix _ _ _

theorem mix_right (w : I → ℝ) (p : X → ℝ) (Q : I → Y → ℝ) :
    pair F p (mix w Q) = avg w (fun i => pair F p (Q i)) := by
  simp only [pair,avg_of_mix]
  exact avg_swap p w fun x i => avg (Q i) (F x)

theorem fair_zero (g : Bits 0 → ℝ) (x : Bits 0) : avg (fair _) g = g x := by
  rw [show g = fun _ => g x from funext fun i => congrArg g (Subsingleton.elim i x)]
  exact avg_const (fair_mass _) _

end LogRank.Saddle
