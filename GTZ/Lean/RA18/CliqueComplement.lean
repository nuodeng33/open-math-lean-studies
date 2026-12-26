module

public import RA18.SparseCliqueExchange
public import RA18.ComplementBalance
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Excluding both the complete family of deletions from an (r+1)-set
and the complete family of extensions of an (r-1)-set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

variable [DecidableEq ι] {I S : Finset ι}

theorem missing_extension (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i < 1) (ho : Obstructed A w)
    (hc : S.card+1=r) :
    ∃ i ∉ S, ∃ x : Fin r → ℝ, gap A w (insert i S) x < 0 := by
  have hr := obstructed_rank ha hw ht ho
  let s := Fintype.card ι - r
  have hn : r+s=Fintype.card ι := by unfold s;omega
  have hu := below_one hw ht
  obtain ⟨B,hB,hh⟩ := paired_exists ha hw hu hn
  have hB' := hh.lost ha hB hw hu hn ho
  have hS : (Sᶜ : Finset ι).card=s+1 := by rw [card_compl];omega
  obtain ⟨i,hi,y,hy⟩ := missing_deletion hB hw ht hB' hS
  have hi' := mem_compl.mp hi
  have he : (insert i S)ᶜ = Sᶜ.erase i := by
    ext j
    by_cases hij : j=i <;> simp [hij]
  refine ⟨i,hi',?_⟩
  by_contra! hf
  have hm := (hh.win_iff ha hB hw hu ((card_insert_of_notMem hi').trans hc)
    (by rw [he,card_erase_of_mem hi,hS,Nat.add_sub_cancel])).mp
    (fun x => sub_nonneg.mp (hf x))
  rw [he] at hm
  exact hy.not_ge (sub_nonneg.mpr (hm y))

theorem row_gap (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i < 1) (ho : Obstructed A w)
    (hc : I.card=r) (hp : Wins A w I) (i : ι) (hi : i ∈ I) :
    ∃ j ∉ I, ∃ x, gap A w (insert j (I.erase i)) x < 0 := by
  have he : (I.erase i).card+1=r := (card_erase_add_one hi).trans hc
  obtain ⟨j,hj,x,hx⟩ := missing_extension ha hw ht ho he
  refine ⟨j,?_,x,hx⟩
  intro h
  have hz : j=i := Classical.byContradiction fun hne => hj (mem_erase.mpr ⟨hne,h⟩)
  subst j
  rw [insert_erase hi] at hx
  exact hx.not_ge (sub_nonneg.mpr (hp x))

theorem col_gap (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i < 1) (ho : Obstructed A w)
    (hc : I.card=r) (hp : Wins A w I) (j : ι) (hj : j ∉ I) :
    ∃ i ∈ I, ∃ x, gap A w (insert j (I.erase i)) x < 0 := by
  have he := (card_insert_of_notMem hj).trans (congrArg (·+1) hc)
  obtain ⟨i,hi,x,hx⟩ := missing_deletion ha hw ht ho he
  rcases mem_insert.mp hi with h|h
  · subst i
    rw [erase_insert hj] at hx
    exact (hx.not_ge (sub_nonneg.mpr (hp x))).elim
  rw [erase_insert_of_ne (show j≠i from fun he => hj (he.symm ▸ h))] at hx
  exact ⟨i,h,x,hx⟩


/-- In the balanced least-rank case, an exchange can also be forced
to remove a prescribed old label together with some other old label. -/
theorem multiple_exit {A : Frame n r} {w : Fin n → ℝ} {I : Finset (Fin n)}
    (he : Extremal A w) (hn : n=2*r)
    (hc : I.card=r) (hp : Wins A w I) (i : Fin n) (hi : i ∈ I) :
    ∃ S : Finset (Fin n), S.card = r ∧ Wins A w S ∧ i ∉ S ∧
      (∃ j ∈ I, j ∉ S ∧ j ≠ i) ∧
      ∀ x : Fin r → ℝ, x ≠ 0 → gap A w S x = 0 → (A *ᵥ x) i ≠ 0 := by
  obtain ⟨B,hB,hh,hwin⟩ := he.dual hn
  have hj : (Iᶜ : Finset (Fin n)).card = r := by rw [card_compl,Fintype.card_fin,hc,hn]; omega
  have hi' : i ∉ Iᶜ := fun h => mem_compl.mp h hi
  obtain ⟨T,ht,j,hj',hji,hne⟩ := multiple_exchange hB.minimum hB.budget hj
    (fun y => sub_nonneg.mpr ((hwin I hc).mp hp y)) i hi'
  have ht' : (Tᶜ : Finset (Fin n)).card = r := by
    rw [card_compl,Fintype.card_fin,ht.card,hn];omega
  have ht'' : Wins B w Tᶜᶜ := by
    rw [compl_compl]
    exact fun y => sub_nonneg.mp (ht.psd y)
  refine ⟨Tᶜ,ht',(hwin _ ht').mpr ht'',fun h => mem_compl.mp h ht.mem,
    ⟨j,by simpa using hji,fun h => mem_compl.mp h hj',hne⟩,?_⟩
  intro x hx hz
  obtain ⟨y,hy,hg,h₁,_⟩ := hh.zero he.minimum.full hB.minimum.full he.minimum.pos
    (below_one he.minimum.pos he.budget) (by rw [compl_compl,ht.card]) ht'' hx hz
  rw [compl_compl] at hg
  exact fun h => ht.detects _ hy hg ((h₁ i).mp h)

end RA18.Weight
