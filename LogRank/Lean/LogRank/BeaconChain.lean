module

public import LogRank.BeaconLive

/-! One fixed update works for every eligible subgroup in the selection argument. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Beacon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Compression
variable {X Y Z I : Type} {H j k u d m q r : ℕ} {n a b t : ℝ}
variable [Fintype I] {A D : Matrix I I ℝ}

variable [Fintype X] [Fintype Z] {G : X → Matrix I I ℝ} {z : X → Z → ℝ}
  {V : Y → I → ℝ} {P : X → Finset Y}

def Bound (G : X → Matrix I I ℝ) (z : X → Z → ℝ) (n t : ℝ) :=
  ∀ p : X → ℝ, Paths.Mass p → ∀ L, Angle.Bridge p t z L →
  ∀ D : Matrix I I ℝ, Angle.short D → ∀ Q : X → Matrix I I ℝ, (∀ x, Angle.short (Q x)) →
  32 * |Angle.tiltBill p L Q (fun x => Dᵀ * G x * D)| ≤
    Angle.price p (fun x => Dᵀ * G x * D) + 1/n^8

theorem chain {h : ℕ} (hn : Size H n) (hi : (Fintype.card I:ℝ) ≤ n)
    (hg : ∀ x, (G x).PosSemidef) (hh : ∀ x, (G x).trace ≤ n^6)
    (hm : ∀ x y, y ∈ P x → V y ⬝ᵥ G x *ᵥ V y ≤ n*(1/n^30))
    (hb : Bound G z n t) (ht : 0 ≤ t) (hd : 0 < d)
    (hz : ∀ i, 8*t*(z i ⬝ᵥ z i) ≤ d)
    (hw : 4*(Fintype.card Z+1)^d ≤ 2^h) :
    ∃ step : Matrix I I ℝ → X → Matrix I I ℝ,
    (∀ j < 10*H, ∀ D T, T ⊆ live G n j D → T.Nonempty →
      ∃ x ∈ T, T.card ≤ 2^h * (T ∩ live G n (j+1) (step D x)).card) ∧
    (∀ j < 10*H, ∀ D U x, Reaches V n j D U → x ∈ live G n j D →
      Reaches V n (j+1) (step D x) (U ∩ P x)) := by
  have hn₀ := hn.pos
  obtain ⟨step,hs⟩ := Parcel.step_exists G hg (tol n) (by unfold tol; positivity)
  refine ⟨step,?_,?_⟩
  · intro j hj D T hT ht'
    obtain ⟨i,hi'⟩ := ht'
    have he : Angle.short D := (mem_filter.mp (hT hi')).2.1
    obtain ⟨Q,hq,hD,heq,hx,_⟩ := hs D
    obtain ⟨ha,_,hcap⟩ := hn.still hj.le
    have hb' (p : X → ℝ) (hp : Paths.Mass p) (L) (hl : Angle.Bridge p t z L) :=
      (hb p hp L hl D he Q hq).trans (add_le_add le_rfl hcap)
    obtain ⟨x,hxT,hw'⟩ := Ferry.large_branch_four
      (G₀ := fun i => Dᵀ * G i * D)
      (G₁ := fun x i => (step D x)ᵀ * G i * step D x)
      heq (fun x => budget hn hj hi (hx x))
      (fun x i => trace_nn (hg i) (step D x))
      ha hb' ⟨i,hi'⟩ (fun i hi => (mem_filter.mp (hT hi)).2.2) ht hd hz
    refine ⟨x,hxT,hw'.trans (Nat.mul_le_mul hw (card_le_card ?_))⟩
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hD x he,
      hi'.trans_eq (cap_succ n j).symm⟩⟩
  intro j _ D U x hU hx
  exact move hn hg hh hm (mem_filter.mp hx).2.1 ((hs D).choose_spec.2.2.2.2 x) hU

end LogRank.Beacon
