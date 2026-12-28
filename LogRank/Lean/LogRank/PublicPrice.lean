module

public import LogRank.SharedMixture

/-! An arbitrary public-coin distribution of Boolean tables
can have a large ordinary rank after averaging. Its relative
potential still has the common price of the branches. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open PolygonXC
variable {p : X → ℝ} {q : Y → ℝ} {c : ℝ}

variable {P : I → X → ℝ} {Q : I → Y → ℝ} {T : Potential X Y}
open Paths
variable {B : J → Matrix X Y ℝ} {W : J → ℝ} {D : J → Potential X Y}

variable {f : J → X → Y → Bool}

omit [Fintype X] [Fintype Y] in
theorem bit_nn (f : X → Y → Bool) (x y) : 0 ≤ bitMatrix f x y := by
  cases he : f x y <;> simp [he]

theorem public_width [Nonempty X] (hw : Mass W)
    (hh : ∀ j, Width (bitMatrix (f j)) n) :
    ∃ T, Relative (lottery W (fun j => bitMatrix (f j))) n T := by
  choose D hd using fun j => relative (below (f j) true) (hh j)
  exact ⟨_,blend_relative hw (fun j => bit_nn (f j)) hd⟩

theorem public_depth [Nonempty X] (hw : Mass W) (hh : ∀ j, Computes (f j) h) :
    ∃ T, Relative (lottery W (fun j => bitMatrix (f j))) (2^h) T :=
  public_width hw (fun j => (hh j).width true)

theorem public_menu [Nonempty X] {b : J → Bool}
    (hw : Mass W) (hh : ∀ j, MenuBound (f j) (b j) (2^k))
    (hc : ∀ j, Panels.price (bitMatrix (f j)).rank k ≤ h) :
    ∃ T, Relative (lottery W (fun j => bitMatrix (f j))) (2^h) T :=
  public_depth hw fun j => (Panels.one_menu (hh j)).weaken (hc j)

end LogRank.Saddle
