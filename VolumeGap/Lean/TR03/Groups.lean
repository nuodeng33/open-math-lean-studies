module

public import TR03.Repeated
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A deterministic transfer on an arbitrary subset. The labels need not be
distinct. Unlabelled positions and repetitions are charged by inverse trace. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H : Sq ι} {A : Sq κ} {q : ι → Option κ} {a c : ℝ}

structure Grouped (H : Sq ι) (A : Sq κ) (q : ι → Option κ) (a : ℝ) : Prop where
  extra : ∀ i, q i = none → H i i ≤ a
  diag : ∀ i b, q i = some b → H i i ≤ A b b
  cross : ∀ i j b d, q i = some b → q j = some d → b ≠ d → H i j = A b d
  same : ∀ i j b, q i = some b → q j = some b → H i i + H j j - H i j - H j i ≤ 4*a

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem diagonal_test {β : Type*} [DecidableEq β] {M N : Sq β} (hd : ∀ i, M i i ≤ N i i)
    (ho : ∀ i j, i ≠ j → M i j = N i j) : (N - M).PosSemidef := by
  have he : N - M = diagonal (fun i => N i i - M i i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h,ho i j h]
  rw [he]
  exact PosSemidef.diagonal fun i => sub_nonneg.mpr (hd i)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem reps_good (hg : Grouped H A q a) {L : Finset κ} {r : L → ι}
    (hr : ∀ i, q (r i) = some i.val) :
    (principal A L - H.submatrix r r).PosSemidef := by
  refine diagonal_test (fun i => hg.diag _ _ (hr i)) ?_
  exact fun i j hne => hg.cross _ _ _ _ (hr i) (hr j) (fun h => hne (Subtype.ext h))

omit [Fintype κ] [DecidableEq κ] in
theorem reps_rest (hh : H.PosDef) (ha : 0 < a) (hg : Grouped H A q a)
    {L : Finset κ} {r : L → ι} (hr : ∀ i, q (r i) = some i.val)
    (hl : ∀ b, (∃ i, q i = some b) → b ∈ L) :
    ((Fintype.card ι : ℝ) - L.card)/a ≤ 4 * (H⁻¹).trace := by
  have hi : Function.Injective r := by
    intro x y he
    apply Subtype.ext
    exact Option.some.inj ((hr x).symm.trans ((congrArg q he).trans (hr y)))
  have he : ((univ : Finset L).image r).card = L.card := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  have hh' := many_costs hh ha (univ.image r)
  rw [he] at hh'
  apply hh'
  intro i hi'
  cases h : q i with
  | none => exact Or.inl (hg.extra i h)
  | some b =>
    let x : L := ⟨b,hl b ⟨i,h⟩⟩
    refine Or.inr ⟨r x,?_,hg.same _ _ b h (hr x)⟩
    exact fun eq => hi' (mem_image.mpr ⟨x,mem_univ _,eq.symm⟩)

/-- Any uniform guarantee of the core transfers to any grouping, with a
dimension-independent factor. -/
theorem group_transfer (hh : H.PosDef) (hA : A.PosDef)
    (hf : (A - a • (1 : Sq κ)).PosSemidef) (ha : 0 < a) (hg : Grouped H A q a)
    (hm : Fintype.card ι ≤ Fintype.card κ)
    (hc : ∀ T : Pick κ (Fintype.card ι), c ≤ invTrace A T.val) :
    c ≤ 5*(H⁻¹).trace := by
  classical
  let L := univ.filter (fun b => ∃ i, q i = some b)
  have hl (b : κ) : b ∈ L ↔ ∃ i, q i = some b := by simp [L]
  have hr : ∀ b : L, ∃ i, q i = some b.val := fun b => (hl b.val).mp b.property
  choose r hr using hr
  have hi : Function.Injective r := by
    intro x y he
    exact Subtype.ext (Option.some.inj ((hr x).symm.trans ((congrArg q he).trans (hr y))))
  have hlt : L.card ≤ Fintype.card ι := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective r hi
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ L) hlt (by rwa [card_univ])
  let f (b : L) : T := ⟨b.val,hT b.property⟩
  have hi' : Function.Injective f := by
    intro b d he
    exact Subtype.ext (congrArg (fun z : T => z.val) he)
  have hlower : c ≤ invTrace A T := hc ⟨T,ht⟩
  have hu := delete_sub (pos_principal hA T) (floor_sub hf Subtype.val_injective) ha hi'
  rw [Fintype.card_coe,Fintype.card_coe,ht] at hu
  have hn := (inv_anti (hh.submatrix hi) (pos_principal hA L) (reps_good hg hr)).trace_nonneg
  rw [trace_sub,sub_nonneg] at hn
  have hs := hn.trans (invTrace_sub hh hi)
  have hs' := reps_rest hh ha hg hr (fun b => (hl b).mpr)
  change invTrace A T ≤ invTrace A L + ((Fintype.card ι : ℝ)-L.card)/a at hu
  change invTrace A L ≤ _ at hs
  linarith only [hlower,hu,hs,hs']

end TR03
