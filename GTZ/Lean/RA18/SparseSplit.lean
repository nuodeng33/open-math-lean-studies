module

public import RA18.SparseSplitSelection
import Mathlib.Tactic.Linarith

/-! Splitting a row forces the contact witnesses at that row to span
the whole input space of a minimum-cost obstruction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset Filter Topology
variable {ι : Type} [Fintype ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {i : ι} {h : Fin r → ℝ}

namespace Split

theorem protected_all [DecidableEq ι] (hm : Minimum A w) (hh : h ≠ 0)
    (hf : ∀ T : Finset ι, Effective A w T i →
      ∃ x : Fin r → ℝ, x ≠ 0 ∧ gap A w T x = 0 ∧ h ⬝ᵥ x = 0)
    (S : Finset (Option ι)) (hc : S.card = r) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), Protected (rows A i h s) (budget w i) S none := by
  by_cases hinj : Set.InjOn (old i) S
  · let T := S.image (old i)
    have ht : T.card = r := (card_image_iff.mpr hinj).trans hc
    by_cases hne : i ∈ T
    · obtain ⟨a,ha,hia⟩ := mem_image.mp hne
      have hg := one_copy A w h hinj ha hia
      have hu : signAt i a ≠ 0 := fun he => by
        have hz := sign_sq hia
        rw [he,zero_pow (by decide : 2 ≠ 0)] at hz
        exact zero_ne_one hz
      by_cases hp : ∀ y, 0 ≤ gap A w T y
      · by_cases hd : ∀ y : Fin r → ℝ, y ≠ 0 → gap A w T y = 0 → (A *ᵥ y) i ≠ 0
        · obtain ⟨u,h₁,h₂⟩ := hm.lost T ht
          obtain ⟨x,hx,hz,hv⟩ := hf T ⟨ht,hne,hp,⟨u,h₁,le_antisymm h₂ (hp u)⟩,hd⟩
          filter_upwards [small_positive] with s hs
          obtain ⟨y,hy⟩ := move_detected hp hz (hd x hx hz) hh hv (mul_ne_zero hu hs.ne')
          exact negative_protected (x := y) (by rw [hg s y];exact hy) _
        push Not at hd
        obtain ⟨x,hx,hz,hv⟩ := hd
        by_cases hq : h ⬝ᵥ x = 0
        · filter_upwards with s
          refine ⟨x,hx,?_,Or.inr (Or.inr ?_)⟩
          · rw [hg s x,moved]
            change gap A w T x + _ + _ ≤ 0
            simp [hz,hq]
          simp [row_eq,old,hv,hq]
        filter_upwards [small_positive] with s hs
        obtain ⟨y,hy⟩ := move_missed hm ht hne hp hz hv hq (mul_ne_zero hu hs.ne')
        exact negative_protected (x := y) (by rw [hg s y];exact hy) _
      push Not at hp
      obtain ⟨x,hx⟩ := hp
      have hv : gap (rows A i h 0) (budget w i) S x < 0 := by
        rw [at_zero A w h hinj];exact hx
      exact (negative_near (gap_cont A w i h S x) hv).mono fun _ hn => negative_protected hn _
    exact Eventually.of_forall (unchosen hm h hc hinj hne)
  exact collapsed hm h hc hinj

end Split

/-- Every nonzero direction is detected at this label by some simple
contact. The set may depend on the direction. -/
theorem contact_spans (hm : Minimum A w) (i : ι) (hh : h ≠ 0) :
    ∃ T : Finset ι, Effective A w T i ∧
      ∀ x : Fin r → ℝ, x ≠ 0 → gap A w T x = 0 → h ⬝ᵥ x ≠ 0 := by
  classical
  by_contra! hf
  have hs : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ S : Finset (Option ι), S.card = r →
      Protected (Split.rows A i h s) (Split.budget w i) S none := by
    rw [Filter.eventually_all]
    intro S
    by_cases hc : S.card = r
    · exact (Split.protected_all hm hh hf S hc).mono fun _ hp _ => hp
    exact Eventually.of_forall fun _ he => (hc he).elim
  obtain ⟨s,hs'⟩ := hs.exists
  apply not_minimum_of_protected _ none hs'
  refine ⟨Split.full_rows hm.full hm.pos i h s,Split.budget_pos hm.pos i,?_,?_⟩
  · intro S hS
    obtain ⟨x,hx,hg,_⟩ := hs' S hS
    exact ⟨x,hx,hg⟩
  intro κ _ B v hb hv hl
  rw [Split.budget_sum]
  exact hm.least B v hb hv hl

theorem Effective.proportional {S : Finset ι} (he : Effective A w S i)
    {x y : Fin r → ℝ} (hx : x ≠ 0) (hg : gap A w S x = 0) (hy : gap A w S y = 0) :
    ∃ t : ℝ, y = t • x := by
  let t := (A *ᵥ y) i / (A *ᵥ x) i
  have hv : (A *ᵥ (y+(-t) • x)) i = 0 := by
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,
      show t*(A *ᵥ x) i = (A *ᵥ y) i from div_mul_cancel₀ _ (he.detects x hx hg),add_neg_cancel]
  have hz : y+(-t) • x = 0 := Classical.byContradiction fun hn =>
    he.detects _ hn ((gap_translate he.psd hg y _).trans hy) hv
  exact ⟨t,sub_eq_zero.mp (by simpa only [neg_smul,sub_eq_add_neg] using hz)⟩

end RA18.Weight
