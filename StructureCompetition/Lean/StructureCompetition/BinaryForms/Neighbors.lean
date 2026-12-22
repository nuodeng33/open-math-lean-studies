module

public import StructureCompetition.BinaryForms.Omitted

/-! The two neighbors of a cut in a finite projective support. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {p q s x b : ℝ} {S : Finset ℝ}

def rest (S : Finset ℝ) (s : ℝ) := (S.image (chart s)).erase (s+π)

theorem chart_top (hs : s∈S) : s+π∈S.image (chart s) :=
  Finset.mem_image.mpr ⟨s,hs,toIocMod_apply_left pi_pos _⟩

theorem rest_card (hl : ∀ t∈S, t∈Ioc b (b+π)) (hs : s∈S) :
    (rest S s).card=S.card-1 := by
  rw [rest,Finset.card_erase_of_mem (chart_top hs),
    Finset.card_image_of_injOn (chart_inj hl s)]

theorem rest_elem (hl : ∀ t∈S, t∈Ioc b (b+π)) (hs : s∈S) :
    x∈rest S s ↔ (x∈S ∧ s<x) ∨ ∃ y∈S, y<s ∧ x=y+π := by
  rw [rest,Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨hn,y,hy,rfl⟩
    rw [chart_step (hl _ hs) (hl _ hy)] at hn ⊢
    split
    · exact .inl ⟨hy,by assumption⟩
    rename_i he
    exact .inr ⟨y,hy,lt_of_le_of_ne (not_lt.mp he) (fun e => hn (by simp [e])),rfl⟩
  rintro (⟨hx,h⟩|⟨y,hy,h,rfl⟩)
  · exact ⟨(show x<s+π by linarith only [(hl _ hx).2,(hl _ hs).1]).ne,
      x,hx,by rw [chart_step (hl _ hs) (hl _ hx),ite_eq_left h]⟩
  exact ⟨(add_lt_add_left h π).ne,
    y,hy,by rw [chart_step (hl _ hs) (hl _ hy),ite_eq_right h.not_gt]⟩

theorem prev_max (hl : ∀ t∈S, t∈Ioc b (b+π)) (hp : Gap S (p,s)) (hn : (rest S s).Nonempty) :
    (rest S s).max' hn=p+π := by
  rw [Finset.max'_eq_iff]
  refine ⟨(rest_elem hl hp.right).mpr (.inr ⟨p,hp.left,hp.lt,rfl⟩),fun x hx => ?_⟩
  rcases (rest_elem hl hp.right).mp hx with ⟨hx,_⟩|⟨y,hy,h,rfl⟩
  · have he : b<p := (hl _ hp.left).1
    linarith only [(hl _ hx).2,he]
  exact add_le_add_left (not_lt.mp (fun e => h.not_ge (hp.next _ hy e))) π

theorem next_min (hl : ∀ t∈S, t∈Ioc b (b+π)) (hq : Gap S (s,q)) (hn : (rest S s).Nonempty) :
    (rest S s).min' hn=q := by
  rw [Finset.min'_eq_iff]
  refine ⟨(rest_elem hl hq.left).mpr (.inl ⟨hq.right,hq.lt⟩),fun x hx => ?_⟩
  rcases (rest_elem hl hq.left).mp hx with ⟨hx,he⟩|⟨y,hy,_,rfl⟩
  · exact hq.next _ hx he
  have he : q≤b+π := (hl _ hq.right).2
  linarith only [he,(hl _ hy).1]

theorem wrap_min (hl : ∀ t∈S, t∈Ioc b (b+π)) (h : S.Nonempty)
    (hp : Gap S (p,S.max' h)) (hn : (rest S (S.max' h)).Nonempty) :
    (rest S (S.max' h)).min' hn=S.min' h+π := by
  rw [Finset.min'_eq_iff]
  have hb := S.max'_mem h
  have he : S.min' h<S.max' h := (S.min'_le _ hp.left).trans_lt hp.lt
  refine ⟨(rest_elem hl hb).mpr (.inr ⟨_,S.min'_mem h,he,rfl⟩),fun x hx => ?_⟩
  rcases (rest_elem hl hb).mp hx with ⟨hx,hx'⟩|⟨y,hy,_,rfl⟩
  · exact (hx'.not_ge (S.le_max' _ hx)).elim
  exact add_le_add_left (S.min'_le _ hy) _

end
end StructureCompetition.BinaryForms
