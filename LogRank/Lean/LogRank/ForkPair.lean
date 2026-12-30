module

public import LogRank.ForkPower

/-! Use the sum law as the common input. This incurs no additive type entropy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

def single (p : Law G) : Source G Unit :=
  ⟨⟨fun _ => 1, fun _ => by norm_num, by simp⟩,fun _ => p⟩

omit [AddCommGroup G] in
theorem single_avg (p : Law G) : (single p).avg = p := by
  apply law_ext
  intro f
  rw [Source.avg,E_mix]
  exact E_const (single p).law (E p f)

omit [AddCommGroup G] in
theorem single_h (p : Law G) : (single p).h = H p := E_const (single p).law (H p)

theorem single_d (p : Law G) : (single p).d = Fork.loss p p := by
  simp only [Source.d_eq,single,E_const]

theorem pair_le (p q v : Law G) :
    Fork.loss (plus p v) (plus q v) ≤ (single (plus (plus p q) v)).d := by
  rw [single_d]
  have hx : plus (plus p v) q = plus (plus p q) v := by rw [plus_assoc,plus_comm v q,← plus_assoc]
  have hy : plus (plus q v) p = plus (plus p q) v := by rw [plus_comm,← plus_assoc]
  have ht := (loss_left (plus p v) (plus q v) q).trans (loss_right _ _ p)
  rwa [hx,hy] at ht

end LogRank.Fork
