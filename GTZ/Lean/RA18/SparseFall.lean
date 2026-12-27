module

public import RA18.SparseFallMenu
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Strict downward perturbations of simultaneous recovery at a true threshold. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Filter Topology Universal Excess
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {T : Finset (Finset ι)}

/-- In every neighborhood of the current data, all simultaneous prices
have a common upper bound strictly below the current total price. -/
def Falls (U : Matrix ι (Fin r) ℝ) (T : Finset (Finset ι)) (t : ℝ) : Prop :=
  ∀ O ∈ 𝓝 U, ∃ H ∈ O, Function.Injective H.mulVec ∧ ∃ b : ℝ,
    b < t ∧ ∀ v, Feasible H T v → (∑ i, v i) ≤ b

theorem Falls.mono {U : Matrix ι (Fin r) ℝ} {R : Finset (Finset ι)} {t : ℝ}
    (h : Falls U T t) (hs : T ⊆ R) : Falls U R t := by
  intro O hO
  obtain ⟨H,hH,hi,b,hb,hv⟩ := h O hO
  exact ⟨H,hH,hi,b,hb,fun v h => hv v (fun S hm => h S (hs hm))⟩

theorem fall_menu (hm : Minimum A w) (hz : Zone r w) (ht : ∑ i, w i ≤ 1) :
    ∃ T : Finset (Finset ι), T ⊆ tightSets A w ∧ T.card = Fintype.card ι ∧
       Best (scaled A w) T w ∧ Falls (scaled A w) T (∑ i, w i) := by
  obtain ⟨J,hJ,hc,hb,P,hn⟩ := sparse_normalized hm
  have hf : Falls (scaled A w) J (∑ i, w i) :=
    fun _ hO => P.fall hn hm.full hm.pos hz ht
      (fun R => (mem_tight.mp (hJ R.property)).1) hO
  obtain ⟨T,hjt,hT,he⟩ := exists_subsuperset_card_eq hJ hc (minimum_zone hm hz).le
  refine ⟨T,hT,he,⟨?_,fun v hv => hb.2 v (fun S h => hv S (hjt h))⟩,hf.mono hjt⟩
  intro S h
  obtain ⟨hs,hg⟩ := mem_tight.mp (hT h)
  exact allows hm.full hm.pos hs hg

theorem fall_all (hm : Minimum A w) (hz : Zone r w) (ht : ∑ i, w i ≤ 1) :
    Best (scaled A w) (tightSets A w) w ∧
    Falls (scaled A w) (tightSets A w) (∑ i, w i) := by
  obtain ⟨T,hT,_,hb,hf⟩ := fall_menu hm hz ht
  refine ⟨⟨?_,fun v hv => hb.2 v (fun S h => hv S (hT h))⟩,hf.mono hT⟩
  intro S h
  obtain ⟨hs,hg⟩ := mem_tight.mp h
  exact allows hm.full hm.pos hs hg

/-- Six contacts recover the prices at the global rank-three threshold.
The family exhibits local competition. Even with arbitrary real prices,
the total value of the simultaneous constraints on these contacts
falls strictly along arbitrarily small changes of frame. -/
theorem six_fall :
    ∃ (B : Frame 6 3) (d : Fin 6 → ℝ) (T : Finset (Finset (Fin 6))),
      T ⊆ tightSets B d ∧ T.card = 6 ∧
      Best (scaled B d) T d ∧ price (scaled B d) T = d ∧
      Minimum B d ∧ (∑ i, d i) ≤ 1 ∧
      ((∑ i, d i) = 1 ↔ ∀ n : ℕ, 3 < n → Claim n 3) ∧
      7 ≤ (tightSets B d).card ∧ NearCompetition B d ∧
      Falls (scaled B d) T (∑ i, d i) := by
  obtain ⟨B,d,hm,ht,he,hc,hn⟩ := six_competition
  obtain ⟨T,hT,hs,hb,hf⟩ := fall_menu hm (Zone.endpoint hm.pos (by decide) (by decide) ht) ht
  exact ⟨B,d,T,hT,by simpa using hs,hb,decoded hb,hm,ht,he,hc,hn,hf⟩

end RA18.Weight.Decoder
