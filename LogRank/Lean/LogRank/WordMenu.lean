module

public import LogRank.PartialReadout
public import LogRank.Menu

/-! A structure on a partial readout is one total word. Its
attainable rows are those whose specified entries agree with it.
We use the finite menu theorem also for positive tolerances below one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open StructureCompetition
variable {m d k : ℕ} {P : X → Fin m → Bool → Prop} {S : Finset X}

def extendsAt (P : X → Fin m → Bool → Prop) (w : Fin m → Bool) (x : X) :=
  ∀ i b, P x i b → w i = b

def tagRow (x : X) := cellCode (x,())

def goals (S : Finset X) : Set ℝ := insert 0 (tagRow '' (S : Set X))

def wordSet (P : X → Fin m → Bool → Prop) (w : Fin m → Bool) : Set ℝ :=
  insert 0 (tagRow '' {x | extendsAt P w x})

def loss (P : X → Fin m → Bool → Prop) (S : Finset X) (k : ℕ) :=
  W (wordSet P) (goals S) k

theorem goals_compact (S : Finset X) : IsCompact (goals S) :=
  (((Set.toFinite _).image _).insert _).isCompact

theorem word_choice {w : Fin m → Bool} {x : X} (ht : 0 ≤ t) (ht' : t < 1) :
    strategyErr (wordSet P) w (tagRow x) ≤ t ↔ extendsAt P w x := by
  rw [strategyErr_eq_infDist_S]
  have hh : (wordSet P w).Nonempty := ⟨0,Set.mem_insert _ _⟩
  constructor
  · intro he
    by_contra hn
    have hu : 1 ≤ Metric.infDist (tagRow x) (wordSet P w) := by
      apply (Metric.le_infDist hh).mpr
      rintro z (rfl | ⟨i,hi,rfl⟩)
      · rw [Real.dist_eq,sub_zero]
        exact (cellCode_pos _).trans (le_abs_self _)
      exact cellCode_sep (fun h => hn ((show i = x from (congrArg Prod.fst h).symm) ▸ hi))
    exact ht'.not_ge (hu.trans he)
  intro he
  have hx : tagRow x ∈ wordSet P w := Set.mem_insert_of_mem _ ⟨x,he,rfl⟩
  exact (Metric.infDist_zero_of_mem hx).trans_le ht

theorem menu_criterion (hk : 0 < k) (ht : 0 ≤ t) (ht' : t < 1) :
    loss P S k ≤ t ↔ ∃ T : Finset (Fin m → Bool),
      T.Nonempty ∧ T.card ≤ k ∧ ∀ x ∈ S, ∃ w ∈ T, extendsAt P w x := by
  have hh : (goals S).Nonempty := ⟨0,Set.mem_insert _ _⟩
  rw [loss,W_le_iff_closed_nbhd_cover _ (goals_compact S) hh hk]
  constructor
  · rintro ⟨T,hn,hw,he⟩
    refine ⟨T,hn,hw,fun x hx => ?_⟩
    have hx' : tagRow x ∈ goals S := Set.mem_insert_of_mem _ ⟨x,hx,rfl⟩
    obtain ⟨w,htw,hu⟩ := Set.mem_iUnion₂.mp (he hx')
    exact ⟨w,htw,(word_choice ht ht').mp hu⟩
  rintro ⟨T,hn,hw,he⟩
  refine ⟨T,hn,hw,?_⟩
  rintro z (rfl | ⟨x,hx,rfl⟩)
  · obtain ⟨w,hw⟩ := hn
    refine Set.mem_iUnion₂.mpr ⟨w,hw,?_⟩
    change strategyErr (wordSet P) w 0 ≤ t
    rw [strategyErr_eq_infDist_S,wordSet,Metric.infDist_zero_of_mem (Set.mem_insert _ _)]
    exact ht
  obtain ⟨w,hw,hu⟩ := he x hx
  exact Set.mem_iUnion₂.mpr ⟨w,hw,(word_choice ht ht').mpr hu⟩

def priceWords (m d : ℕ) := (m+1)^(height (m+1)*d+1)

theorem price_pos (m d : ℕ) : 0 < priceWords m d := by unfold priceWords; positivity

theorem word_loss (hh : Profile.Consistent P)
    (hv : ∀ D, Profile.Shattered P S D → D.card ≤ d) :
    loss P S (priceWords m d) ≤ 0 := by
  classical
  obtain ⟨p,hp⟩ := Profile.color_vc hh hv
  let w (i : Profile.Code m (height (m+1)*d+1)) (j : Fin m) :=
    decide (∃ x ∈ S, p x = i ∧ P x j true)
  apply (menu_criterion (price_pos m d) le_rfl zero_lt_one).mpr
  refine ⟨univ.image w,univ_nonempty.image _,card_image_le.trans ?_,fun x hx => ?_⟩
  · rw [card_univ,Profile.code_size]; exact le_rfl
  refine ⟨w (p x),mem_image_of_mem _ (mem_univ _),?_⟩
  rintro j (_|_) h
  · apply decide_eq_false
    rintro ⟨y,hy,he,hu⟩
    exact Bool.noConfusion (hp y hy x hx he j true false hu h)
  exact decide_eq_true ⟨x,hx,rfl,h⟩

end LogRank.Angle
