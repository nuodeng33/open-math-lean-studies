module
public import StructureCompetition.Angular.WeightedMenu

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
variable {s : ℕ}
abbrev Word (s : ℕ) := Fin s → Bool
def diffs (σ τ : Word s) : Finset (Fin s) := univ.filter fun i => σ i ≠ τ i
def flip (τ : Word s) (A : Finset (Fin s)) : Word s := fun i => if i ∈ A then !(τ i) else τ i
theorem flip_diffs (σ τ : Word s) : flip τ (diffs σ τ) = σ := by
  funext i; simp only [flip,diffs,mem_filter,mem_univ,true_and]
  cases σ i <;> cases τ i <;> simp
theorem diffs_flip (τ : Word s) (A : Finset (Fin s)) : diffs (flip τ A) τ = A := by
  ext i
  simp only [diffs,flip]
  by_cases h : i ∈ A <;> cases τ i <;> simp [h]
theorem uniform_disagreement (σ τ : Word s) :
    disagreement (fun _ => (1:ℝ)/s) σ τ = ((diffs σ τ).card:ℝ)/s := by
  classical
  unfold disagreement diffs
  conv_lhs => enter [2,i]; rw [←ite_not]
  rw [←Finset.sum_filter]
  simp [div_eq_mul_inv]

theorem exists_near_word (hs : 0<s) {T : Finset (Word s)} (ht : T.Nonempty) {D : ℝ}
    (hD : sSup (cubeValues T ht) ≤ D) (σ : Word s) :
    ∃ τ ∈ T, (diffs σ τ).card ≤ ⌊D*s⌋₊ := by
  let w : Fin s → ℝ := fun _ => 1/s
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hw : T.inf' ht (disagreement w σ) ∈ cubeValues T ht := by
    refine ⟨σ,w,fun _ => by dsimp [w]; positivity,?_,rfl⟩
    simp [w,hs'.ne',div_eq_mul_inv]
  obtain ⟨τ,hτ,e⟩ := Finset.exists_mem_eq_inf' ht (disagreement w σ)
  have b := (le_csSup (cubeValues_bdd T ht) hw).trans hD
  rw [e] at b
  change disagreement (fun _ => (1:ℝ)/s) σ τ ≤ D at b
  rw [uniform_disagreement] at b
  exact ⟨τ,hτ,Nat.le_floor ((div_le_iff₀ hs').mp b)⟩

def subsetsThrough (s r : ℕ) : Finset (Finset (Fin s)) :=
  (range (r+1)).biUnion fun j => (univ : Finset (Fin s)).powersetCard j
theorem subsetsThrough_card (s r : ℕ) :
    (subsetsThrough s r).card = ∑ j ∈ range (r+1), s.choose j := by
  rw [subsetsThrough,card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro A hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
theorem mem_subsetsThrough {r : ℕ} {A : Finset (Fin s)} :
    A ∈ subsetsThrough s r ↔ A.card ≤ r := by
  simp only [subsetsThrough,mem_biUnion,mem_range,mem_powersetCard,subset_univ,true_and]
  constructor
  · rintro ⟨j,hj,he⟩; omega
  · intro h; exact ⟨A.card,by omega,rfl⟩
def ball (τ : Word s) (r : ℕ) : Finset (Word s) := (subsetsThrough s r).image (flip τ)
theorem mem_ball {τ σ : Word s} {r : ℕ} :
    σ ∈ ball τ r ↔ (diffs σ τ).card ≤ r := by
  constructor
  · intro h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    simpa [diffs_flip] using (mem_subsetsThrough.mp hA)
  · intro h
    exact mem_image.mpr ⟨_,mem_subsetsThrough.mpr h,flip_diffs _ _⟩
theorem ball_volume (τ : Word s) (r : ℕ) :
    (ball τ r).card = ∑ j ∈ range (r+1), s.choose j := by
  rw [ball,card_image_of_injective,subsetsThrough_card]
  exact (show Function.LeftInverse (fun σ => diffs σ τ) (flip τ) from diffs_flip τ).injective
theorem sphere_cover_bound (hs : 0<s) {T : Finset (Word s)} (ht : T.Nonempty) {D : ℝ}
    (hD : sSup (cubeValues T ht) ≤ D) :
    2^s ≤ T.card * ∑ j ∈ range (⌊D*s⌋₊+1), s.choose j := by
  let r := ⌊D*s⌋₊
  have h : T.biUnion (fun τ => ball τ r) = univ := by
    apply eq_univ_of_forall
    intro σ
    obtain ⟨τ,hτ,hστ⟩ := exists_near_word hs ht hD σ
    exact mem_biUnion.mpr ⟨τ,hτ,mem_ball.mpr hστ⟩
  have v := Finset.card_biUnion_le (s:=T) (t:=fun τ => ball τ r)
  rw [h] at v
  simpa [Fintype.card_pi,ball_volume,r] using v
end StructureCompetition.Angular.WeightedCube
