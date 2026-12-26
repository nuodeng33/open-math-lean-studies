module

public import RA18.UnitModel
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Balanced obstructions can be chosen with unit rows in both
complementary representations, sharing one positive weight vector. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}
open scoped Classical

theorem Extremal.right {A : Frame n r} {w : Fin n → ℝ} (h : Extremal A w)
    {C : Frame r r} (hc : IsUnit C) : Extremal (A*C) w :=
  ⟨h.posRank,h.smaller,h.lower,h.upper,independent_right hc h.independent,
    h.budget,h.minimum.change hc⟩

theorem Extremal.same_min {A : Frame n r} {w v : Fin n → ℝ} (h : Extremal A w)
    (hv : Minimum A v) : Extremal A v :=
  ⟨h.posRank,h.smaller,h.lower,h.upper,h.independent,
    (hv.least _ _ h.minimum.full h.minimum.pos h.minimum.lost).trans_lt h.budget,hv⟩

theorem tight_card_dual {A B : Frame n r} {w : Fin n → ℝ} (hn : n=2*r)
    (hw : ∀ S : Finset (Fin n), S.card=r → (Wins A w S ↔ Wins B w Sᶜ)) :
    (tightSets A w).card = (tightSets B w).card := by
  let f : Finset (Fin n) → Finset (Fin n) := fun S => Sᶜ
  have hf : Function.Injective f := fun s t h =>
    calc s = sᶜᶜ := (compl_compl s).symm
         _ = tᶜᶜ := congrArg (fun S => Sᶜ) h
         _ = t := compl_compl _
  have he : (tightSets A w).image f = tightSets B w := by
    ext S
    constructor
    · intro hs
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
      obtain ⟨hc,ht⟩ := mem_tight.mp hT
      exact mem_tight.mpr ⟨by unfold f; rw [card_compl,Fintype.card_fin,hc,hn];omega,
        (hw _ hc).mp ht⟩
    intro hs
    obtain ⟨hc,ht⟩ := mem_tight.mp hs
    have hS : (Sᶜ : Finset (Fin n)).card = r := by rw [card_compl,Fintype.card_fin,hc,hn];omega
    exact mem_image.mpr ⟨Sᶜ,mem_tight.mpr ⟨hS,(hw Sᶜ hS).mpr (by rwa [compl_compl])⟩,compl_compl _⟩
  rw [← he,card_image_of_injective _ hf]

theorem paired_units {A : Frame n r} {w : Fin n → ℝ} (he : Extremal A w) (hn : n=2*r) :
    ∃ (U V : Frame n r) (v : Fin n → ℝ), Extremal U v ∧ Extremal V v ∧ Paired U V v ∧
      (∀ i, sq (U i) = 1) ∧ (∀ i, sq (V i) = 1) ∧
      ∀ S : Finset (Fin n), S.card=r → (Wins U v S ↔ Wins V v Sᶜ) := by
  let p := fun j => ∃ (B : Frame n r) (u : Fin n → ℝ), Extremal B u ∧ (tightSets B u).card=j
  have hp : ∃ j, p j := ⟨_,A,w,he,rfl⟩
  obtain ⟨B,v,hb,hc⟩ := Nat.find_spec hp
  obtain ⟨D,hd,hh,hw⟩ := hb.dual hn
  have hmin : TightMin B v := ⟨hb.minimum,fun z hz =>
    hc.le.trans (Nat.find_min' hp ⟨B,z,hb.same_min hz,rfl⟩)⟩
  have hmin' : TightMin D v := ⟨hd.minimum,fun z hz =>
    (tight_card_dual hn hw).ge.trans (hc.le.trans (Nat.find_min' hp ⟨D,z,hd.same_min hz,rfl⟩))⟩
  obtain ⟨C,hC,h₁⟩ := hmin.units he.posRank
  obtain ⟨F,hF,h₂⟩ := hmin'.units he.posRank
  have hq : Paired (B*C) (D*F) v := by
    intro x y
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact hh _ _
  refine ⟨_,_,v,hb.right hC,hd.right hF,hq,h₁,h₂,fun S hs => ?_⟩
  exact hq.win_iff (hb.right hC).minimum.full (hd.right hF).minimum.full hb.minimum.pos
    (below_one hb.minimum.pos hb.budget) hs (by rw [card_compl,Fintype.card_fin,hs,hn];omega)


/-- Finite tests for a balanced obstruction. No other dimension
or minimization over auxiliary systems occurs in these conditions. -/
structure Side [DecidableEq ι] (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Prop where
  full : Function.Injective A.mulVec
  independent : LinearIndependent ℝ (moment A)
  units : ∀ i, sq (A i) = 1
  blocked : Obstructed A w
  many : ∀ i, r ≤ (contactsAt A w i).card
  enters : ∀ I : Finset ι, I.card = r → Wins A w I → ∀ j ∉ I,
    ∃ T : Finset ι, Effective A w T j ∧ ∃ k ∈ T, k ∉ I ∧ k ≠ j
  missing : ∀ S : Finset ι, S.card = r+1 →
    ∃ i ∈ S, ∃ x, gap A w (S.erase i) x < 0
  absent : ∀ S : Finset ι, S.card+1 = r →
    ∃ i ∉ S, ∃ x, gap A w (insert i S) x < 0

theorem extremal_side {A : Frame n r} {w : Fin n → ℝ} (h : Extremal A w)
    (hu : ∀ i, sq (A i) = 1) : Side A w := by
  have hm := h.minimum
  exact ⟨hm.full,h.independent,hu,hm.lost,contact_count hm,
    fun _ hc hp => multiple_exchange hm h.budget hc (fun x => sub_nonneg.mpr (hp x)),
    fun _ => missing_deletion hm.full hm.pos h.budget hm.lost,
    fun _ => missing_extension hm.full hm.pos h.budget hm.lost⟩

/-- An exact obstruction format for the rank-three weighted conjecture. -/
theorem three_iff_pair :
    ¬ Weighted 3 ↔ ∃ (A B : Frame 6 3) (w : Fin 6 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i < 1 ∧ Paired A B w ∧ Side A w ∧ Side B w ∧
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
    exact ⟨A,B,w,ha.minimum.pos,ha.budget,hp,extremal_side ha hu,extremal_side hb hv,hc⟩
  rintro ⟨A,_,w,hw,ht,_,hA,_⟩ h
  exact triple_reduction.mp h A w hA.full hA.independent hw ht hA.blocked

end RA18.Weight
