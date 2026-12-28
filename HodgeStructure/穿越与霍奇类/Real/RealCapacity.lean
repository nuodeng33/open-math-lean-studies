import CycleHorizon
import RealPick
import RealRecover

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

open OrderWindow

variable {e : ℕ} {A : Type}

def RealModes (F : Modes r) := ∀ i, ∃ a : ℝ, F.a i = (a:ℂ)

def PositiveModes (F : Modes r) := ∀ i, ∃ a : ℝ, F.a i = (a:ℂ) ∧ 0 < a

/-- The same alternating interpolation theorem limits the *total*
number of winning budgets, allowing arbitrary gaps between them. -/
theorem sparse_capacity (F : Modes r) (hr : 2 ≤ r) (hR : RealModes F)
    (he : e+1 < r) (hh : e+2 < r ∨ PositiveModes F) (x : Profile r)
    (S : Finset ℕ) (h : ∀ n ∈ S, Ends F x e n) : S.card ≤ e+1 := by
  by_contra! hb
  obtain ⟨U,_,hu,hu'⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset S)
    (by simp : (∅ : Finset ℕ).card ≤ e+2) (show e+2 ≤ S.card by omega)
  choose a ha using hR
  have hn (i) : a i ≠ 0 := fun hi => F.nz i (by rw [ha,hi,Complex.ofReal_zero])
  have hi : Function.Injective a := fun i j e => F.inj (by rw [ha i,ha j,e])
  have ex : ∃ T : Finset ℕ, T.card = r ∧ (Alternates T ∨ ∀ i, 0 < a i) ∧
      ∀ k ∈ T, ∃ n ∈ U, ∃ i : ℕ, e < i ∧ i < r ∧ k = n+i := by
    rcases hh with hl|hp
    · obtain ⟨T,ht,ht',hz⟩ := pick_alternating U hl hu'
      exact ⟨T,ht,Or.inl ht',hz⟩
    obtain ⟨T,ht,hz⟩ := pick_loose U he hu'
    refine ⟨T,ht,Or.inr ?_,hz⟩
    intro i
    obtain ⟨v,hv,hv'⟩ := hp i
    rwa [Complex.ofReal_injective ((ha i).symm.trans hv)]
  obtain ⟨T,ht,ht',hz⟩ := ex
  let l : Fin r := ⟨0,by omega⟩
  have hv : x.val l = 0 := by
    refine sample_visible a hn hi (T := T) (by rw [Fintype.card_fin,ht]) ht' x.val ?_ l
    intro k hk
    obtain ⟨n,hnu,i,he',hi',rfl⟩ := hz k hk
    have hm := h n (hu hnu) i he' hi'
    simp only [read,ha] at hm
    exact hm
  exact one_ne_zero ((x.property l rfl).symm.trans hv)

theorem finite_upper (F : A → Modes r) (hr : 2 ≤ r) (hm : r ≤ m) (a : A)
    (hj : 0 < j) (hn : N ≤ j*(e+1)) (b : ℕ) :
    Covers (slack F m e b N) j := by
  have h (t : ℕ) : ∃ x : Profile r, Wins (F a) x (b+t*(e+1)+e) :=
    (exists_winner (F a) hr _).exists
  choose x hx using h
  let p (t : ℕ) := (a,x t)
  refine ⟨(range j).image p,(nonempty_range_iff.mpr hj.ne').image _,
    card_image_le.trans (card_range _).le,?_⟩
  intro i
  let t := i.val/(e+1)
  have ht : t < j := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (i.isLt.trans_le hn)
  refine ⟨p t,mem_image_of_mem _ (mem_range.mpr ht),?_⟩
  rw [slack_iff F hr hm]
  have h₁ : t*(e+1) ≤ i.val := Nat.div_mul_le_self _ _
  have h₂ : i.val < (t+1)*(e+1) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  rw [Nat.succ_mul] at h₂
  exact leftward _ _ (hx t) (by omega) (by omega)

theorem real_cover [Nonempty A] (F : A → Modes r) (hr : 2 ≤ r) (hm : r ≤ m)
    (realF : ∀ a, RealModes (F a)) (he : e+1 < r)
    (hh : ∀ a, e+2 < r ∨ PositiveModes (F a)) (b N j : ℕ) (hj : 0 < j) :
    Covers (slack F m e b N) j ↔ N ≤ j*(e+1) := by
  refine ⟨?_,fun h => finite_upper F hr hm (Classical.arbitrary A) hj h b⟩
  rintro ⟨T,_,hc,h⟩
  let S (x : A × Profile r) :=
    (Ico b (b+N)).filter (fun i => Ends (F x.1) x.2 e i)
  have hs (x : A × Profile r) : (S x).card ≤ e+1 :=
    sparse_capacity (F x.1) hr (realF _) he (hh _) x.2 (S x)
      (fun _ hx => (mem_filter.mp hx).2)
  have sub : Ico b (b+N) ⊆ T.biUnion S := by
    intro k hk
    have hl := mem_Ico.mp hk
    let i : Fin N := ⟨k-b,by omega⟩
    obtain ⟨x,hx,hx'⟩ := h i
    refine mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hk,?_⟩⟩
    rw [slack_iff F hr hm] at hx'
    rwa [show b+i.val=k from Nat.add_sub_of_le hl.1] at hx'
  calc
    N = (Ico b (b+N)).card := by rw [Nat.card_Ico]; omega
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ x ∈ T, (S x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ T, (e+1) := sum_le_sum (fun x _ => hs x)
    _ = T.card*(e+1) := by simp
    _ ≤ j*(e+1) := Nat.mul_le_mul_right _ hc

end Renewal
end SpectralMenu
end
