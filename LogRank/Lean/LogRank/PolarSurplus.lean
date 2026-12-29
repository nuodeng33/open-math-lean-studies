module

public import LogRank.PolarNumbers

/-! Surplus is preserved on exchange of the two alphabets. Two further bits suffice for a constant relative gain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v : ℝ}

def Surplus (f : X → Y → Bool) (c : ℕ) (u : ℝ) :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ u ≤ 1-a-b ∧ Frequent f (1-a) (1-b) c

theorem Surplus.transpose (hp : Surplus f c u) : Surplus (Function.swap f) c u := by
  obtain ⟨a,b,ha,hb,h,hf⟩ := hp
  exact ⟨b,a,hb,ha,by linarith,hf.transpose⟩

theorem Frequent.shift (hp : Frequent f (1-a) (1-b) c)
    (hb : 0 ≤ b) (hm : a+b ≤ 1) :
    Frequent f (1-grow a) (1-b*b) (c+1) := by
  rw [grow,sub_sub_cancel]
  exact hp.square (by linarith) hb

theorem one_or_two (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) (h : u ≤ 1-a-b)
    (hp : Frequent f (1-a) (1-b) c) (hs : 1/8 ≤ a+b) (hab : a ≤ b) :
    Surplus f (c+2) (u*(33/32)) := by
  have hs' : a+b < 1 := by linarith
  have hq := hp.shift hb hs'.le
  have hx : 0 ≤ grow a := grow_pos ha (by linarith)
  have hy : 0 ≤ b*b := mul_self_nonneg _
  by_cases hd : 1/32 ≤ b-a
  · refine ⟨grow a,b*b,hx,hy,?_,hq.weaken le_rfl le_rfl (by omega)⟩
    rw [gap]
    exact mul_le_mul h (by linarith) (by norm_num) (by linarith)
  have hm : b*b+grow a ≤ 1 := by
    linarith only [gap a b,mul_nonneg (hu.le.trans h) (show 0 ≤ 1+(b-a) by linarith)]
  refine ⟨grow a*grow a,grow (b*b),mul_self_nonneg _,grow_pos hy (by linarith),?_,
    (hq.transpose.shift hx hm).transpose⟩
  have hh := double_gap hs (le_of_not_ge hd) hs' hab
  linarith only [hh,h]

end LogRank.Polar
