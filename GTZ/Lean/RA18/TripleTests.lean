module

public import RA18.LinkMenu
public import RA18.LinkFinite
public import RA18.JointLocal
public import RA18.ContactRead
public import RA18.SparseIndexSide
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-row obstruction with a common balance certificate, strict
completion away from finitely many directions, and a lower bound on the
number of pairs needed to complete all unit directions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open StructureCompetition
open scoped Classical

structure Tested (A : Frame 6 3) (w : Fin 6 → ℝ) : Prop extends Side A w where
  active : ∀ z : ↥(tightSets A w) → Fin 3 → ℝ,
    (∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0) →
    Function.Injective (readings A w z).mulVec ∧
    (∃ p : ↥(tightSets A w) → ℝ, (∀ S, 0 < p S) ∧
      ∀ i, ∑ S, p S * ((A *ᵥ z S) i)^2 = 1) ∧
    ∃ p : ↥(tightSets A w) → ℝ, Joint.Certificate A w z p ∧
      (∀ x, ∑ S, p S * (x ⬝ᵥ z S)^2 = sq x) ∧
      (∀ i h, (∑ S, if i ∈ S.val then p S * (A i ⬝ᵥ z S) * (h ⬝ᵥ z S) else 0) =
        w i * (A i ⬝ᵥ h)) ∧
      ∑ S, p S * sq (z S) = 3
  exterior : ∀ b, 1 < sq b → Link.Completes A w b
  exceptional : (Link.misses A w).Finite
  signed : ∀ i h, h ≠ 0 → A i ⬝ᵥ h = 0 → Link.Signed A w i h ∧ Link.Signed A w i (-h)
  competition : W_inf (Link.cap A w) (Link.target 3) = 0 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 5 → 0 < W (Link.cap A w) (Link.target 3) j
  complement : ∀ I : Finset (Fin 6), I.card = 3 → Wins A w I →
    Wins A w Iᶜ ∨ (∃ z, gap A w Iᶜ z < 0) ∧
      ∃ x y : Fin 3 → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ x ⬝ᵥ y = 0 ∧
        ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → 0 < gap A w Iᶜ (a • x + b • y)

theorem extremal_tested {A : Frame 6 3} {w : Fin 6 → ℝ}
    (he : Extremal A w) (hu : ∀ i, sq (A i) = 1) : Tested A w := by
  have hs := extremal_side he hu
  have hn : Fintype.card (Fin 6) = 3*(3+1)/2 := by rw [Fintype.card_fin]
  have hm := he.minimum
  have hi := he.independent
  refine ⟨hs,?_,fun _ => Link.outside hm hi hn hu,Link.finite_misses hm hi hn hu,
    Link.two_signs hm hi hn hu,Link.rank_three_menu he hu,
    fun _ => hs.complement_inertia⟩
  intro z hz
  obtain ⟨p,hp⟩ := Joint.certificate hm hz
  refine ⟨hm.read_all he.posRank hi z hz,hm.read_prices he.posRank hi z hz,p,hp,
    hp.parseval hi hn hu,?_,?_⟩
  · intro i h
    refine Eq.trans ?_ (hp.by_label hi hn hu i h)
    exact sum_congr rfl fun S _ => by by_cases hh : i ∈ S.val <;> simp [hh]
  simpa using hp.price_total hi hn hu

theorem three_iff_tested :
    ¬ Weighted 3 ↔ ∃ (A B : Frame 6 3) (w : Fin 6 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i < 1 ∧ Paired A B w ∧ Tested A w ∧ Tested B w ∧
        ∀ S : Finset (Fin 6), S.card=3 → (Wins A w S ↔ Wins B w Sᶜ) := by
  constructor
  · intro h
    have ho : ¬ Original := fun he => h (weighted_of_original he (by decide : 1 ≤ 3))
    obtain ⟨r,n,C,v,he⟩ := minimum_exists ho
    have hr := he.rank
    have hs : r=3 := by
      by_contra hn
      exact h (he.smaller 3 (by decide) (by omega))
    subst r
    have hn := he.six
    subst n
    obtain ⟨A,B,w,ha,hb,hp,hu,hv,hc⟩ := paired_units he (by decide)
    exact ⟨A,B,w,ha.minimum.pos,ha.budget,hp,extremal_tested ha hu,extremal_tested hb hv,hc⟩
  rintro ⟨A,B,w,hw,ht,hp,hA,hB,hc⟩
  exact three_iff_pair.mpr ⟨A,B,w,hw,ht,hp,hA.toSide,hB.toSide,hc⟩

end RA18.Weight
