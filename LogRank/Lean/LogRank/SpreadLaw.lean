module

public import LogRank.SampleBounds
public import LogRank.IsometricProbe

/-! Finite probability laws and expectations for the additive argument. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


abbrev Law (A : Type) [Fintype A] := {p : A → ℝ // Paths.Mass p}

def E (p : Law A) (f : A → ℝ) := ∑ a, p.val a * f a

theorem nn (p : Law A) (a : A) : 0 ≤ p.val a := p.property.1 a
theorem total (p : Law A) : ∑ a, p.val a = 1 := p.property.2

variable {p : Law A} {f g : A → ℝ}

theorem witness (p : Law A) : ∃ a, 0 < p.val a := by
  by_contra! h
  have hs := sum_nonpos (s := univ) fun a _ => h a
  rw [total] at hs
  exact one_pos.not_ge hs

theorem E_const (p : Law A) (r : ℝ) : E p (fun _ => r) = r := by
  rw [E,← Finset.sum_mul,total,one_mul]

theorem E_add (p : Law A) (f g : A → ℝ) :
    E p (fun a => f a + g a) = E p f + E p g := by simp [E,mul_add,sum_add_distrib]

theorem E_sub (p : Law A) (f g : A → ℝ) :
    E p (fun a => f a - g a) = E p f - E p g := by simp [E,mul_sub,sum_sub_distrib]

theorem E_mul (p : Law A) (t : ℝ) (f : A → ℝ) :
    E p (fun a => t * f a) = t * E p f := by
  rw [E,E,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_le (h : ∀ a, 0 < p.val a → f a ≤ g a) : E p f ≤ E p g := by
  refine sum_le_sum fun a _ => ?_
  rcases (nn p a).eq_or_lt with he|ha
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h a ha) ha.le

theorem E_eq (h : ∀ a, 0 < p.val a → f a = g a) : E p f = E p g :=
  le_antisymm (E_le fun a ha => (h a ha).le) (E_le fun a ha => (h a ha).ge)

theorem E_tight (h : ∀ a, 0 < p.val a → f a ≤ g a) (he : E p f = E p g)
    (a : A) (ha : 0 < p.val a) : f a = g a := by
  by_contra hne
  have hs : E p f < E p g := by
    unfold E
    refine sum_lt_sum ?_ ?_
    case refine_2 => exact ⟨a,mem_univ _,mul_lt_mul_of_pos_left ((h a ha).lt_of_ne hne) ha⟩
    intro b _
    rcases (nn p b).eq_or_lt with hb|hb
    · simp [← hb]
    exact mul_le_mul_of_nonneg_left (h b hb) hb.le
  exact hs.ne he

theorem E_swap (p : Law A) (q : Law B) (w : A → B → ℝ) :
    E p (fun a => E q (w a)) = E q (fun b => E p (fun a => w a b)) := by
  simp only [E,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end LogRank.Spread
