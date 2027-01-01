import PuEval
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Basic

noncomputable section
open Finset
namespace Punctured

variable {A I B : Type} [CommRing A] [AddCommGroup B] {C D : Page}

def axis (u : A) (b : ℕ) : A := if b = 0 then u else 0

def grd (G : ℕ → AddSubgroup A) (p : ℕ) (v : ℕ → A) : Prop :=
  ∀ b ≤ p, v b ∈ G (p-b)

structure Support (G : ℕ → AddSubgroup A) (p : ℕ) (x : A)
    (s : Finset I) (z : I → ℕ → A) (B : Type) [AddCommGroup B] (C : Page) where
  rho : (ℕ → A) →+ B
  res : B →+ C.H
  deg : ∀ {w}, grd G p w → res (rho w) ∈ C.grade (2*p)
  cycle : ∀ i ∈ s, grd G p (z i)
  gysin : ∀ {w}, grd G p w → rho w = 0 →
    ∃ v : ℕ → A, v p = 0 ∧ ∀ b ≤ p, w b = twist x v b
  kernel : ∀ {y : B}, res y = 0 → ∃ k : I → ℤ, y = ∑ i ∈ s, k i • rho (z i)

variable {G : ℕ → AddSubgroup A} {p : ℕ} {x u : A} {s : Finset I} {z : I → ℕ → A}

theorem axis_grade (hu : u ∈ G p) : grd G p (axis u) := by
  intro b _
  by_cases h : b = 0
  · simpa [axis,h] using hu
  · simp [axis,h]

theorem Support.extract (d : Support G p x s z B C) (hu : u ∈ G p)
    (h : d.res (d.rho (axis u)) = 0) :
    ∃ k : I → ℤ, u = ∑ i ∈ s, (k i : A) * vert x p (z i) := by
  obtain ⟨k, hk⟩ := d.kernel h
  have hv : d.rho (axis u - ∑ i ∈ s, k i • z i) = 0 := by
    rw [map_sub,map_sum]
    simp only [map_zsmul,hk,sub_self]
  have hd : grd G p (axis u - ∑ i ∈ s, k i • z i) := by
    intro b hb
    rw [Pi.sub_apply,Finset.sum_apply]
    apply sub_mem (axis_grade hu b hb)
    clear hv hk
    classical
    have aux (t : Finset I) (ht : t ⊆ s) : (∑ i ∈ t, (k i • z i) b) ∈ G (p-b) := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
        rw [sum_insert hi,Pi.smul_apply]
        have hi' := d.cycle i (ht (mem_insert_self i t)) b hb
        exact add_mem ((G (p-b)).zsmul_mem hi' _) (ih fun _ hq => ht (mem_insert_of_mem hq))
    exact aux s (Subset.refl _)
  obtain ⟨v,hp,he⟩ := d.gysin hd hv
  refine ⟨k,vert_read x u p s z k v hp ?_⟩
  intro b hb
  have e := he b hb
  rw [Pi.sub_apply,Finset.sum_apply,sub_eq_iff_eq_add] at e
  simp only [Pi.smul_apply,zsmul_eq_mul,axis] at e
  exact e.trans (add_comm _ _)

end Punctured
