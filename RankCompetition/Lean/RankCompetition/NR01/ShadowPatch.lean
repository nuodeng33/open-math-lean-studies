module

public import RankCompetition.NR01.ShadowSeventyFour
public import RankCompetition.NR01.ShadowOneNine

/-!
# Regular supports in two bounded angular neighborhoods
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

structure Patch (i : Fin n) : Prop where
  left : F.ready i
  right : F.ready (i+1)
  nearby : ∀ k : ℕ, k ≤ 2 → F.dual.ready (i+(k:Fin n)) ∧ F.dual.ready (i-(k:Fin n))
  area : ∀ k : ℕ, k ≤ 8 → F.dual.regular (i+(k:Fin n)) ∧ F.dual.regular (i-(k:Fin n))
  strip : ∀ k : ℕ, k ≤ 9 → F.regular (i+(k:Fin n)) ∧ F.regular (i+1-(k:Fin n))

theorem mirror_patch (h : F.Patch i) : F.mirror.Patch (-(i+1)) := by
  refine ⟨F.mirror_ready (by rw [neg_neg];exact h.right),
    F.mirror_ready (by rw [show -(-(i+1)+1) = i by abel];exact h.left),?_,?_,?_⟩
  · intro k hk
    obtain ⟨h₁,h₂⟩ := h.nearby k hk
    constructor
    · apply F.row_mirror_ready
      rw [show -(-(i+1)+(k:Fin n))-1 = i-k by abel]
      exact h₂
    apply F.row_mirror_ready
    rw [show -(-(i+1)-(k:Fin n))-1 = i+k by abel]
    exact h₁

  · intro k hk
    obtain ⟨h₁,h₂⟩ := h.area k hk
    change F.dual.regular (-(-(i+1)+(k:Fin n))-1) ∧ F.dual.regular (-(-(i+1)-(k:Fin n))-1)
    rw [show -(-(i+1)+(k:Fin n))-1 = i-k by abel,show -(-(i+1)-(k:Fin n))-1 = i+k by abel]
    exact ⟨h₂,h₁⟩
  intro k hk
  obtain ⟨h₁,h₂⟩ := h.strip k hk
  change F.regular (-(-(i+1)+(k:Fin n))) ∧ F.regular (-(-(i+1)+1-(k:Fin n)))
  rw [show -(-(i+1)+(k:Fin n)) = i+1-k by abel,show -(-(i+1)+1-(k:Fin n)) = i+k by abel]
  exact ⟨h₂,h₁⟩

theorem patch_rows (h : F.Patch i) :
    F.dual.ready (i-1-1) ∧ F.dual.ready (i-1) ∧ F.dual.ready i ∧
    F.dual.ready (i+1) ∧ F.dual.ready (i+1+1) := by
  have h0 := (h.nearby 0 (by decide)).1
  have h1 := h.nearby 1 (by decide)
  have h2 := h.nearby 2 (by decide)
  rw [Nat.cast_ofNat,show (2:Fin n) = 1+1 by ring,← add_assoc,← sub_sub] at h2
  simp only [Nat.cast_one] at h1
  exact ⟨h2.2,h1.2,by simpa using h0,h1.1,h2.1⟩

theorem surrounding (h : F.Patch i) (j : Fin n) (h1 : 1 ≤ (i-j).val)
    (h2 : (i-j).val ≤ 2) {x : Fin n} (hx : (x-j).val ≤ 9) :
    F.regular x ∧ F.dual.regular x ∧ F.regular (x+1) := by
  let k := (x-j).val
  let l := (i-j).val
  have hk : (k:Fin n) = x-j := Restricted.cast_gap _ _
  have hl : (l:Fin n) = i-j := Restricted.cast_gap _ _
  have hk' : k ≤ 9 := hx
  have hl' : 1 ≤ l ∧ l ≤ 2 := ⟨h1,h2⟩
  rcases le_total l k with he|he
  · have ha := (h.area (k-l) (by omega)).1
    have hb := (h.strip (k-l) (by omega)).1
    have hc := (h.strip (k-l+1) (by omega)).1
    rw [Nat.cast_succ] at hc
    rw [Nat.cast_sub he,hk,hl] at ha hb hc
    rw [show i+(x-j-(i-j))=x by abel] at ha hb
    rw [show i+(x-j-(i-j)+1)=x+1 by abel] at hc
    exact ⟨hb,ha,hc⟩
  have ha := (h.area (l-k) (by omega)).2
  have hb := (h.strip (l-k+1) (by omega)).2
  have hc := (h.strip (l-k) (by omega)).2
  rw [Nat.cast_succ] at hb
  rw [Nat.cast_sub he,hk,hl] at ha hb hc
  rw [show i-(i-j-(x-j))=x by abel] at ha
  rw [show i+1-(i-j-(x-j)+1)=x by abel] at hb
  rw [show i+1-(i-j-(x-j))=x+1 by abel] at hc
  exact ⟨hb,ha,hc⟩

theorem patch_bands (h : F.Patch i) (hd : d ≤ 7) (hk : r+1-d ≤ 7) :
    F.Band (i-1) ∧ F.Band (i-1-1) ∧ F.dual.Band (i-1) := by
  have h1 := (dist_step F.size (i-1)).1
  have h2 := (dist_step F.size (i-1-1)).2
  rw [sub_add_cancel] at h1
  rw [sub_add_cancel,sub_add_cancel] at h2
  have hA := fun x hx => F.surrounding h (i-1) h1.ge (by omega) (x := x) hx
  have hB := fun x hx => F.surrounding h (i-1-1) (by omega) h2.le (x := x) hx
  refine ⟨fun x hx => ⟨(hA x (by omega)).1,(hA x (by omega)).2.1⟩,
    fun x hx => ⟨(hB x (by omega)).1,(hB x (by omega)).2.1⟩,?_⟩
  intro x hx
  refine ⟨(hA x (by omega)).2.1,?_⟩
  change (F.A (x+1)).card = r+1-(r+1-d)
  rw [show r+1-(r+1-d) = d by have := F.dim;omega]
  exact (hA x (by omega)).2.2

end Perimeter

end RankCompetition.NR01.Odd.Cubic
