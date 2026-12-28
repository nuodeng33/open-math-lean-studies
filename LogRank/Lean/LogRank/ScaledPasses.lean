module

public import LogRank.ScaledPropagation
public import LogRank.IntrinsicPasses

/-! Choose the retained sublists by span rank. The physical cap is allowed to exceed the test count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


variable {P : X → Y → Matrix (Key Z d) I ℝ} {s a : ℕ}

theorem scaled_lists (hb : 2^limit s ≤ b) (ha : a ≤ s) (hr : r ≤ b^a)
    (hp : spanBound P (r^2+r)) (ht : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E (d := d) z x * P x y = 0) :
    ∃ R : X → Square.Op Z d, (∀ x, Angle.mass (R x) ≤ 1) ∧
      ∃ U, Counts b 1 T U ∧ NextTest z R b P U := by
  obtain ⟨R,hR,U,hU⟩ := damp_advance_rank z T P (enough_tests hb ha hr) hp ht hu he
  refine ⟨R,hR,U,fun x => ?_,fun x y hy => (hU x).2.2.2 y hy⟩
  obtain ⟨hs,hne,hcost,_⟩ := hU x
  refine ⟨hs,hne,hcost.trans ?_⟩
  rw [Nat.cast_one,one_mul]
  exact rank_charge hb ha hr

set_option exponentiation.threshold 3000

def ScaledPass (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (b t c : ℕ) :=
  ∃ (V : Type) (_inst : Fintype V) (z' : X → V → ℝ) (e : Recoding z z' d) (U : X → Finset Y),
    Counts b t T U ∧ Fintype.card V ≤ b^roundsSize d t c ∧
    (∀ x, en (z' x) ≤ 4^t * (en (z x) + (t:ℝ)*(↑(b^16):ℝ)^64)) ∧ SafeRead e P U t b

theorem scaled_passes (hb : 2^limit s ≤ b) (ha : a ≤ s) (hr : r ≤ b^a)
    (hd : d+1 ≤ b) (t : ℕ) (hz : Fintype.card Z ≤ b^c)
    (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E (d := d) z x * P x y = 0) :
    ScaledPass z T P b t c := by
  induction t generalizing c Z I T with
  | zero =>
    exact ⟨Z,inferInstance,z,Recoding.refl z _,T,Counts.self hT _,hz,by simp,safe_zero he⟩
  | succ t ih =>
    obtain ⟨R,hR,U,hU,hg⟩ := scaled_lists hb ha hr hp hT hu he
    have hZ := unrestricted_width (by have := room_base hb; omega : 2 ≤ b) hd hz
    let z₁ := widen ((2:ℝ) • z) R (liftSize b)
    let A := remnant z R b P
    have hm (x y) : Angle.mass (A x y) ≤ 1 := (remnant_mass x y).trans (hu x y)
    have hn (x y) : E (d := d) z₁ x * A x y = 0 := remnant_zero x y
    obtain ⟨V,inst,z',e,T',hT',hc,hz',hf⟩ :=
      ih hZ hp.remnant_rank hU.pos hm hn
    have hG : NextTest z R b P T' := fun x y hy => hg x y ((hT' x).1 hy)
    refine ⟨V,inst,z',_,T',?_,hc,?_,safe_succ he hG hf⟩
    · simpa only [Nat.add_comm 1] using hU.trans hT'
    intro x
    have h₁ := widen_bound ((2:ℝ) • z) R (liftSize b) x (hR x)
    change en (z₁ x) ≤ en ((2:ℝ) • z x) + _ at h₁
    rw [liftSize_sq,Square.en_factor] at h₁
    apply (hz' x).trans
    rw [pow_succ _ t,Nat.cast_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h₁,show 0 ≤ (↑(b^16):ℝ)^64 by positivity,
      show 0 ≤ (t:ℝ)*(↑(b^16):ℝ)^64 by positivity]

end LogRank.Rounds
