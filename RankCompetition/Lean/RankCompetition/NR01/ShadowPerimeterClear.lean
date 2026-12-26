module

public import RankCompetition.NR01.ShadowPerimeterSix

/-!
# A locally regular neighborhood of a pair of vertices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

open Fin.CommRing

structure Clear (i : Fin n) : Prop where
  all : ∀ j, F.regular j
  left : F.ready i
  right : F.ready (i+1)
  nearby : ∀ k : ℕ, k ≤ 2 → F.dual.ready (i+(k:Fin n)) ∧ F.dual.ready (i-(k:Fin n))
  area : ∀ k : ℕ, k ≤ 9 → F.dual.regular (i+(k:Fin n)) ∧ F.dual.regular (i-(k:Fin n))

theorem mirror_clear (h : F.Clear i) : F.mirror.Clear (-(i+1)) := by
  refine ⟨fun j => h.all (-j),F.mirror_ready (by rw [neg_neg];exact h.right),
    F.mirror_ready (by rw [show -(-(i+1)+1) = i by abel];exact h.left),?_,?_⟩
  · intro k hk
    obtain ⟨h₁,h₂⟩ := h.nearby k hk
    constructor
    · apply F.row_mirror_ready
      rw [show -(-(i+1)+(k:Fin n))-1 = i-k by abel]
      exact h₂
    apply F.row_mirror_ready
    rw [show -(-(i+1)-(k:Fin n))-1 = i+k by abel]
    exact h₁
  intro k hk
  obtain ⟨h₁,h₂⟩ := h.area k hk
  change F.dual.regular (-(-(i+1)+(k:Fin n))-1) ∧ F.dual.regular (-(-(i+1)-(k:Fin n))-1)
  rw [show -(-(i+1)+(k:Fin n))-1 = i-k by abel,show -(-(i+1)-(k:Fin n))-1 = i+k by abel]
  exact ⟨h₂,h₁⟩

theorem close_rows (h : F.Clear i) :
    F.dual.ready (i-1-1) ∧ F.dual.ready (i-1) ∧ F.dual.ready i ∧
    F.dual.ready (i+1) ∧ F.dual.ready (i+1+1) := by
  have h0 := (h.nearby 0 (by decide)).1
  have h1 := h.nearby 1 (by decide)
  have h2 := h.nearby 2 (by decide)
  rw [Nat.cast_ofNat,show (2:Fin n) = 1+1 by ring,← add_assoc,← sub_sub] at h2
  simp only [Nat.cast_one] at h1
  exact ⟨h2.2,h1.2,by simpa using h0,h1.1,h2.1⟩

theorem clear_band (h : F.Clear i) (j : Fin n) (hj : (i-j).val ≤ 2)
    {x : Fin n} (hx : (x-j).val ≤ 9) : F.dual.regular x := by
  let k := (x-j).val
  let l := (i-j).val
  have hk : (k:Fin n) = x-j := Restricted.cast_gap _ _
  have hl : (l:Fin n) = i-j := Restricted.cast_gap _ _
  rcases le_total l k with he|he
  · have ha := (h.area (k-l) ((Nat.sub_le _ _).trans hx)).1
    rw [Nat.cast_sub he,hk,hl,show i+(x-j-(i-j))=x by abel] at ha
    exact ha
  have ha := (h.area (l-k) ((Nat.sub_le _ _).trans (hj.trans (by decide)))).2
  rw [Nat.cast_sub he,hk,hl,show i-(i-j-(x-j))=x by abel] at ha
  exact ha

theorem bands (h : F.Clear i) (hd : d ≤ 7) (hk : r+1-d ≤ 7) :
    F.Band (i-1) ∧ F.Band (i-1-1) ∧ F.dual.Band (i-1) := by
  have h1 := (dist_step F.size (i-1)).1
  have h2 := (dist_step F.size (i-1-1)).2
  rw [sub_add_cancel] at h1
  rw [sub_add_cancel,sub_add_cancel] at h2
  refine ⟨fun x hx => ⟨h.all _,F.clear_band h _ (by omega : (i-(i-1)).val ≤ 2) (by omega)⟩,
    fun x hx => ⟨h.all _,F.clear_band h _ h2.le (by omega)⟩,?_⟩
  intro x hx
  refine ⟨F.clear_band h _ (by omega : (i-(i-1)).val ≤ 2) (by omega),?_⟩
  change (F.A (x+1)).card = r+1-(r+1-d)
  rw [show r+1-(r+1-d) = d by have := F.dim;omega]
  exact h.all _

end Perimeter

end RankCompetition.NR01.Odd.Cubic
