module

public import LogRank.RamseyMenu

/-! Arbitrary Boolean postprocessing of the component values.
A common index has to support all components on the same pair. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

open StructureCompetition LogRankConjecture
variable {g : Layer N}

variable {I : Type} [Fintype I] {F : I → Layer N}

def Combines (g : Layer N) (F : I → Layer N) : Prop :=
  ∃ op : (I → Bool) → Bool, ∀ x y, g x y = op (fun i => F i x y)

theorem cell_index (f : Layer N) {r s : ℕ} (h₀ : Covers f false r)
    (h₁ : Covers f true s) :
    ∃ c : Fin N → Fin r ⊕ Fin s, ∀ x y, c x = c y → f x y = f x x := by
  obtain ⟨A,B,_,hs,hc⟩ := rectangles_of_covers h₀ h₁ univ univ
  choose c hp using fun x => hc x (mem_univ _) x (mem_univ _)
  refine ⟨c,fun x y he => ?_⟩
  obtain ⟨b,hb⟩ := hs (c x)
  have hy : y ∈ B (c x) := he.symm ▸ (hp y).2
  exact (hb x (hp x).1 y hy).trans (hb x (hp x).1 x (hp x).2).symm

theorem Combines.count [DecidableEq I] (e : Combines g F)
    (hd : ∀ i, g i i = true) (hm : ¬ mono g m)
    (K : I → Bool → ℕ) (hk : ∀ i, 0 < K i true)
    (h : ∀ i b, Covers (F i) b (K i b)) :
    N < (∏ i, (K i false + K i true))*m := by
  classical
  obtain ⟨op,he⟩ := e
  choose c hc using fun i => cell_index (F i) (h i false) (h i true)
  let C := (i : I) → Fin (K i false) ⊕ Fin (K i true)
  let _ : Nonempty C := ⟨fun i => .inr ⟨0,hk i⟩⟩
  by_contra! ht
  have hp : Fintype.card C * m ≤ Fintype.card (Fin N) := by
    simp only [C,Fintype.card_pi,Fintype.card_sum,Fintype.card_fin]
    exact ht
  obtain ⟨_,l,hl⟩ := same_class (fun x i => c i x) hp
  apply hm
  refine ⟨true,l,fun x y _ => ?_⟩
  have hu := (hl x).trans (hl y).symm
  have hx : (fun i => F i (l x) (l y)) = (fun i => F i (l x) (l x)) :=
    funext fun i => hc i _ _ (congrFun hu i)
  exact (he _ _).trans ((congrArg op hx).trans ((he _ _).symm.trans (hd _)))

theorem Combines.defect [DecidableEq I] (e : Combines g F)
    (hd : ∀ i, g i i = true) (hm : ¬ mono g m)
    (K : I → Bool → ℕ) (hk : ∀ i b, 0 < K i b)
    (hn : (∏ i, (K i false+K i true))*m ≤ N) :
    ∃ i b, 1 ≤ menuError (F i) b (K i b) ∧
      ∀ (J : Type) [Finite J] [Nonempty J] (S : J → Set ℝ) (T : Set ℝ) (δ : ℝ),
        MenuObservation (F i) b S T δ → 1-4*δ ≤ W S T (K i b) - W_inf S T := by
  have hf : ¬ ∀ i b, Covers (F i) b (K i b) :=
    fun h => hn.not_gt (e.count hd hm K (fun i => hk i _) h)
  push Not at hf
  obtain ⟨i,b,h⟩ := hf
  exact ⟨i,b,(no_cover_iff_gap _ _ (hk _ _)).mp h,
    fun _ _ _ _ _ _ ho => (ho.gap (hk _ _) h).2.1⟩

end LogRank.FourTree
