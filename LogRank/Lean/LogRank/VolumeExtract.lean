module

public import LogRank.VolumeTough

/-! The obstruction is an unmodified restriction of the original inputs. The same restriction works for every smaller density budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open Subtable

theorem listed [Fintype I] (l : I ↪ X) :
    ∃ A : Finset X, ∃ u : I ≃ ↥A, ∀ i, (u i).val = l i := by
  let A := univ.map l
  let p (i : I) : ↥A := ⟨l i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hp : Function.Bijective p := by
    refine ⟨fun i j h => l.injective (congrArg Subtype.val h),?_⟩
    intro a
    obtain ⟨i,_,hi⟩ := mem_map.mp a.property
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨A,Equiv.ofBijective p hp,fun _ => rfl⟩

variable [Fintype X] [Fintype Y] {g : X → Y → Bool} {L : ℝ}

theorem tough_of_sets (h : ∀ (U : Finset X) (V : Finset Y),
    Fintype.card X ≤ 2^q*U.card → Fintype.card Y ≤ 2^q*V.card →
    areaRoot ↥U ↥V*L < nuclear (Paths.signed (cut g U V))) : Tough g q L := by
  intro I J _ _ l e hl he
  obtain ⟨U,a,ha⟩ := listed l
  obtain ⟨V,b,hb⟩ := listed e
  have hx := Fintype.card_congr a
  have hy := Fintype.card_congr b
  rw [hx,Fintype.card_coe] at hl
  rw [hy,Fintype.card_coe] at he
  have ht := h U V hl he
  rw [← reindex _ a b] at ht
  have hm : (Paths.signed (cut g U V)).submatrix a b =
      Paths.signed (fun i j => g (l i) (e j)) := by
    ext i j
    simp [Paths.signed,cut,ha,hb]
  rw [hm] at ht
  unfold areaRoot at ht ⊢
  rwa [hx,hy]

theorem extract (hr : (commMatrix g).rank ≤ r) (hl : 1 ≤ 2*L)
    (hd : cost r q L < detCommComplexity g) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y),
      Tough (fun i j => g (l i) (e j)) q L := by
  have hx : ¬ Access g q L := fun ha => hd.not_ge (bound ha hl hr)
  unfold Access at hx
  push Not at hx
  obtain ⟨I,J,hi,hj,hu,hv,l,e,he⟩ := hx
  exact ⟨I,J,hi,hj,hu,hv,l,e,tough_of_sets he⟩

end LogRank.Volume
