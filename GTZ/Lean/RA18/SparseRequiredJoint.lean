module

public import RA18.SparseRequiredBound
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrary null choices allow simultaneous effectiveness at all omitted labels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι] {U : Frame r m}

theorem required (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hc : I.card = m+1) (hu : Function.Injective U.mulVec)
    (hn : ∀ z, gap A w Iᶜ (U *ᵥ z) ≤ 0) :
    ∃ (S : Finset ι) (y : Fin r → ℝ) (v : I → ℝ),
      (∀ i ∈ I, Effective A w S i) ∧ y ≠ 0 ∧ gap A w S y = 0 ∧
      (∀ i : I, 0 < v i * (A *ᵥ y) i.val) ∧
      ∀ x, ∑ i : I, v i * (A *ᵥ (U *ᵥ x)) i.val = 0 := by
  classical
  have he (S : Tests A w) : ∃ y, (y ≠ 0 ∧ gap A w S.val y = 0) ∧
      (I ⊆ S.val → (∀ i ∈ I, (A *ᵥ y) i ≠ 0) → ∀ i ∈ I, Effective A w S.val i) := by
    obtain ⟨hs,hi⟩ := mem_tight.mp S.property
    obtain ⟨z,hz,hg⟩ := hm.lost S.val hs
    have hz' := le_antisymm hg (sub_nonneg.mpr (hi z))
    by_cases h : ∀ i ∈ I, ∀ x, x ≠ 0 → gap A w S.val x = 0 → (A *ᵥ x) i ≠ 0
    · exact ⟨z,⟨hz,hz'⟩,fun hsub _ i hei =>
        ⟨hs,hsub hei,fun x => sub_nonneg.mpr (hi x),⟨z,hz,hz'⟩,h i hei⟩⟩
    push Not at h
    obtain ⟨i,hI,x,hx,hx',hz₀⟩ := h
    exact ⟨x,⟨hx,hx'⟩,fun _ h₀ => False.elim (h₀ i hI hz₀)⟩
  choose z hz using he
  obtain ⟨p,hp⟩ := Joint.certificate hm (z := z) (fun S => (hz S).1)
  let Q : Data A w := ⟨hm,ht,z,fun S => (hz S).1.2,p,hp⟩
  obtain ⟨S,v,_,hsub,hv,he⟩ := Q.orientation hc hu hn
  have hh (i) (h : i ∈ I) : (A *ᵥ z S) i ≠ 0 := right_ne_zero_of_mul (hv ⟨i,h⟩).ne'
  exact ⟨S.val,z S,v,(hz S).2 hsub hh,(hz S).1.1,(hz S).1.2,hv,he⟩

theorem direction {x : Fin r → ℝ} (hx : x ≠ 0) (hn : gap A w Iᶜ x ≤ 0) :
    ∃ U : Frame r 1, Function.Injective U.mulVec ∧
      (∀ z, gap A w Iᶜ (U *ᵥ z) ≤ 0) ∧ U *ᵥ 1 = x := by
  let U : Frame r 1 := Matrix.of fun i _ => x i
  have he (z : Fin 1 → ℝ) : U *ᵥ z = z 0 • x := by
    funext i
    simp [U,mulVec,dotProduct,mul_comm]
  refine ⟨U,?_,fun z => ?_,by rw [he,Pi.one_apply,one_smul]⟩
  · intro y z h
    rw [he,he] at h
    have hz : (y 0 - z 0) • x = 0 := by rw [sub_smul,h,sub_self]
    have hi := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)
    funext j
    rw [Subsingleton.elim j 0,hi]
  rw [he,Joint.gap_as_sum,mulVec_smul]
  refine le_trans (b := (z 0)^2 * gap A w Iᶜ x) ?_
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn)
  rw [Joint.gap_as_sum,mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,mul_pow];ring)

theorem pair {i j : ι} (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hij : i ≠ j) {x : Fin r → ℝ} (hx : x ≠ 0)
    (hn : gap A w ({i,j} : Finset ι)ᶜ x ≤ 0) :
    ∃ (S : Finset ι) (y : Fin r → ℝ), Effective A w S i ∧ Effective A w S j ∧
      y ≠ 0 ∧ gap A w S y = 0 ∧
      ((A *ᵥ x) i * (A *ᵥ y) i) * ((A *ᵥ x) j * (A *ᵥ y) j) < 0 := by
  obtain ⟨U,hu,hn',he⟩ := direction hx hn
  obtain ⟨S,y,v,h,h₁,h₂,hv,h₃⟩ := required hm ht (by simp [hij]) hu hn'
  let a : ↥({i,j} : Finset ι) := ⟨i,by simp⟩
  let b : ↥({i,j} : Finset ι) := ⟨j,by simp⟩
  refine ⟨S,y,h i a.property,h j b.property,h₁,h₂,?_⟩
  have hc : (univ : Finset ↥({i,j} : Finset ι)) = {a,b} := by
    ext l
    simp only [mem_univ,mem_insert,mem_singleton,true_iff,Subtype.ext_iff]
    exact mem_insert.mp l.property |>.imp id mem_singleton.mp
  have ha : a ≠ b := fun h => hij (congrArg Subtype.val h)
  have hh := h₃ 1
  rw [hc,sum_pair ha,he] at hh
  change v a * (A *ᵥ x) i + v b * (A *ᵥ x) j = 0 at hh
  have hi : v a * (A *ᵥ x) i ≠ 0 := by
    intro h₀
    have h₄ : (A *ᵥ x) i = 0 := (mul_eq_zero.mp h₀).resolve_left
      (left_ne_zero_of_mul (hv a).ne')
    rw [h₀,zero_add] at hh
    have h₅ : (A *ᵥ x) j = 0 := (mul_eq_zero.mp hh).resolve_left
      (left_ne_zero_of_mul (hv b).ne')
    rw [gap_parts hm.pos (below_one hm.pos ht),compl_compl,sum_pair hij,
      tailPart,tailPart,h₄,h₅] at hn
    have h₆ : ∀ k ∈ ({i,j} : Finset ι)ᶜ, (A *ᵥ x) k = 0 := by
      intro k hk
      have hr := single_le_sum (f := fun l => (headPart w (A *ᵥ x) l)^2)
        (fun l _ => sq_nonneg _) hk
      have hz : headPart w (A *ᵥ x) k = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith only [hn,hr]) (sq_nonneg _))
      exact (mul_eq_zero.mp hz).resolve_left
        (Real.sqrt_pos.mpr (sub_pos.mpr (below_one hm.pos ht k))).ne'
    apply hx
    apply hm.full
    rw [mulVec_zero]
    funext k
    by_cases hk : k ∈ ({i,j} : Finset ι)ᶜ
    · exact h₆ k hk
    simp only [mem_compl,mem_insert,mem_singleton,not_not] at hk
    rcases hk with rfl | rfl
    · exact h₄
    exact h₅
  have hu' : (v a * (A *ᵥ x) i) * (v b * (A *ᵥ x) j) < 0 := by
    have hg := sq_pos_of_ne_zero hi
    nlinarith only [congrArg (fun t => v a * (A *ᵥ x) i * t) hh,hg]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (v a * v b))
  rw [mul_zero]
  have h₀ := mul_neg_of_neg_of_pos hu' (mul_pos (hv a) (hv b))
  change v a * (A *ᵥ x) i * (v b * (A *ᵥ x) j) *
    (v a * (A *ᵥ y) i * (v b * (A *ᵥ y) j)) < 0 at h₀
  linarith only [h₀]

end RA18.Weight.Universal
