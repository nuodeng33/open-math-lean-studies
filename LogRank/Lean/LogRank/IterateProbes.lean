module

public import LogRank.PropagateReads

/-! Select the next sublists independently at every anchor. The
new coordinate system is shared by all the anchors and all labels. -/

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


set_option exponentiation.threshold 10000

variable {P : X → Y → Matrix (Key Z d) I ℝ}

theorem next_lists (hw : wide d c b) (hz : Fintype.card Z ≤ b^c)
    (hi : Fintype.card I ≤ b^c) (hT : ∀ x, (T x).Nonempty)
    (hp : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E (d := d) z x * P x y = 0) :
    ∃ R : X → Square.Op Z d, (∀ x, Angle.mass (R x) ≤ 1) ∧
      ∃ U, Counts b 1 T U ∧ GoodOn z R b P U := by
  have hd := hw.room hz hi
  obtain ⟨R,hr,U,hu⟩ := Jet.advance z T P hd.1 hd hT hp he
  refine ⟨R,hr,U,fun x => ?_,fun x y hy => (hu x).2.2.2 y hy⟩
  obtain ⟨hs,hne,hcost,_⟩ := hu x
  refine ⟨hs,hne,hcost.trans ?_⟩
  rw [Fintype.card_prod,Nat.cast_mul,Nat.cast_one,one_mul]
  exact setup_charge (le_trans (by decide) hw.1) hw.2.2.1 hi (hw.keys_card hz)

def Passed (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (b t c : ℕ) :=
  ∃ (V : Type) (_inst : Fintype V) (z' : X → V → ℝ) (e : Extension z z' d) (U : X → Finset Y),
    Counts b t T U ∧ Fintype.card V ≤ b^roundsSize d t c ∧
    (∀ x, en (z' x) ≤ en (z x) + (t:ℝ)*(↑(b^16):ℝ)^64) ∧ Tested e P U t b

theorem passes (hr : ready d t c b) (ht : t ≤ d) (hz : Fintype.card Z ≤ b^c)
    (hi : Fintype.card I ≤ b^c) (hT : ∀ x, (T x).Nonempty)
    (hp : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E (d := d) z x * P x y = 0) :
    Passed z T P b t c := by
  induction t generalizing c Z I T with
  | zero =>
    exact ⟨Z,inferInstance,z,Extension.refl z _,T,Counts.self hT _,hz,by simp,tested_zero he⟩
  | succ t ih =>
    obtain ⟨hw,hr⟩ := hr
    obtain ⟨R,hR,U,hU,hg⟩ := next_lists hw hz hi hT hp he
    obtain ⟨hZ,hI⟩ := hw.new_dims hz hi
    let z₁ := widen z R (liftSize b)
    let A := residual z R b P
    have hm (x y) : Angle.mass (A x y) ≤ 1 :=
      (Square.nextResidual_mass z R _ x _).trans (hp x y)
    have hn (x y) : E (d := d) z₁ x * A x y = 0 := Square.nextResidual_zero z R _ x _
    obtain ⟨V,inst,z',e,T',hT',hc,hz',hf⟩ := ih hr (by omega) hZ hI hU.pos hm hn
    have hG : GoodOn z R b P T' := fun x y hy => hg x y ((hT' x).1 hy)
    refine ⟨V,inst,z',_,T',?_,hc,?_,tested_succ ht he hG hf⟩
    · simpa only [Nat.add_comm 1] using hU.trans hT'
    intro x
    have h₁ : en (z₁ x) ≤ en (z x) + liftSize b ^ 2 :=
      widen_bound z R (liftSize b) x (hR x)
    rw [liftSize_sq] at h₁
    rw [Nat.cast_succ]
    linarith only [hz' x,h₁]

end LogRank.Rounds
