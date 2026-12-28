module

public import LogRank.LiftResult

/-! Any fixed list of orders guaranteeing uniform refits must meet every doubling interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

def Hits (T : Finset ℕ) (s : ℕ) := ∃ t ∈ T, s < t ∧ t ≤ s+s

theorem hits_many {T : Finset ℕ} (h : ∀ i ≤ j, Hits T (2^i)) :
    j+1 ≤ T.card := by
  have hl (i : Fin (j+1)) := h i (Nat.le_of_lt_succ i.isLt)
  unfold Hits at hl
  choose t ht hlo hhi using hl
  have hlt : StrictMono t := by
    intro x y hxy
    have he : 2^x.val + 2^x.val ≤ 2^y.val := by
      rw [← Nat.mul_two,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (show x.val+1 ≤ y.val from hxy)
    exact lt_of_le_of_lt ((hhi x).trans he) (hlo y)
  have hh := Fintype.card_le_of_injective (fun i => (⟨t i,ht i⟩ : T))
    (fun i j hij => hlt.injective (congrArg Subtype.val hij))
  simpa only [Fintype.card_fin,Fintype.card_coe] using hh

open Grade

/-- The uniform guarantee tested here only asks to refit an exact signed
Boolean column. It permits all output words up to the doubled length. -/
def CoversFits (T : Finset ℕ) (k d : ℕ) (C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (x : X) (f : X → Unit → Bool)
    (p : Key Z d → ℝ) (a L R ε : ℝ),
    0 < a → a ≤ ε → ε ≤ 1 → 2*(k:ℝ) ≤ L → (2*(k:ℝ)/L)^k ≤ ε → 1 ≤ R →
    ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2 →
    DegreeLE p k → p (empty Z d) = 0 → en p ≤ 1 →
    let u := damp Z d L *ᵥ p
    let q := quad (-a) u
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ u =
      (a/2) * (Paths.signed f i () - Paths.signed f x ())) →
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ q = 0) →
    (∀ t ∈ T, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ pos (fun _ => 1) d z x) →
      en (Square.read H q t) ≤ ε^2*(1+Angle.mass H)) →
    ∃ g : Key Z (d+d) → ℝ, (∀ i,
        Jet.eval (R • (z i - z x)) ⬝ᵥ g = Jet.eval (z i - z x) ⬝ᵥ u) ∧ en g^2 ≤ C*ε

variable {T : Finset ℕ} {C : ℝ}

theorem CoversFits.band (h : CoversFits T k d C) (hd : 2*k ≤ d) (hs : 1 ≤ s)
    (hk : 6*s ≤ k) : Hits T s := by
  by_contra hbad
  obtain ⟨τ,L,R,a,ε,p,_,hm,hv,hq,_⟩ := linear_obstruction hs hk hd C
  let I := Fin (2^(s-1))
  let b := Fintype.card I + Fintype.card I
  let z := lifted I b R⁻¹ τ
  have hdeg : DegreeLE p k := fun w hw => hm.degree w (lt_of_le_of_lt (by omega) hw)
  have ht := h z ∅ whole p a L R ε hm.signal hm.offset hm.price hm.left hm.left_tail hm.right
    hm.right_tail hdeg hm.at_zero hm.norm hv hq
  have he := hm.signal.trans_le hm.offset
  refine absurd (ht ?_) ?_
  · intro t ht' H hH hp
    rw [unit_pos] at hp
    rcases le_or_gt t s with hl|hl
    · exact (hm.test t hl H hH hp).le.trans
        (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (Angle.mass_nn H)))
    have hh : s+s < t := lt_of_not_ge fun hle => hbad ⟨t,ht',hl,hle⟩
    rw [hm.above hh H hp,en,zero_dotProduct]
    exact mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (Angle.mass_nn H))
  rintro ⟨g,hg,hprice⟩
  exact (hm.expensive g hg).not_ge (hprice.trans
    (mul_le_mul_of_nonneg_right (le_max_left C _) he.le))

theorem CoversFits.card (h : CoversFits T k d C) (hd : 2*k ≤ d) (hk : 6*2^j ≤ k) :
    j+1 ≤ T.card :=
  hits_many fun _ hi => h.band hd (Nat.two_pow_pos _)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)).trans hk)

end LogRank.NilTest
