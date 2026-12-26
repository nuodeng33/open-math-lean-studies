import RankCompetition.TR05.Remaining
import RankCompetition.TR05.Witness

/-!
Under exactly the sampling and identification conventions of TR-05,
two modes of size at least r suffice, in any order. No condition is
imposed on the format obtained by decreasing each mode by two.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

open Pair

/-- Full boundary differential, including all modes outside the pencil. -/
theorem two_large_test (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (B C : Fin d) (hne : B ≠ C) (hb : r ≤ n B) (hc : r ≤ n C) :
    ∃ (p : Entry n) (a b : Fin r) (x : Space p r),
      a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  have hex : ∃ A : Fin d, A ≠ B ∧ A ≠ C := by
    by_cases h : B.val ≠ 0 ∧ C.val ≠ 0
    · exact ⟨⟨0,by omega⟩,by intro e; have t : 0=B.val := congrArg Fin.val e;omega,
      by intro e; have t : 0=C.val := congrArg Fin.val e;omega⟩
    by_cases g : B.val ≠ 1 ∧ C.val ≠ 1
    · exact ⟨⟨1,by omega⟩,by intro e; have t : 1=B.val := congrArg Fin.val e;omega,
      by intro e; have t : 1=C.val := congrArg Fin.val e;omega⟩
    exact ⟨⟨2,by omega⟩,by intro e; have t : 2=B.val := congrArg Fin.val e;omega,
      by intro e; have t : 2=C.val := congrArg Fin.val e;omega⟩
  obtain ⟨A,h1,h2⟩ := hex
  let H : Layout n r := {
    p := fun j => ⟨0,by have := hn j;omega⟩
    a := ⟨0,by omega⟩
    b := ⟨1,hr⟩
    sep := by simp
    A := A
    B := B
    C := C
    ab := h1
    ac := h2
    bc := hne
    e := ⟨1,hn A⟩
    e0 := by simp
    f := Fin.castLEEmb hb
    g := Fin.castLEEmb hc
    fo := rfl
    gz := rfl }
  exact ⟨H.p,H.a,H.b,H.sample,H.sep,H.amp_a,H.test⟩

/-- Divergence of the actual expected ordinary condition number. -/
theorem two_large (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (B C : Fin d) (hne : B ≠ C) (hb : r ≤ n B) (hc : r ≤ n C) :
    InfiniteMean n r := by
  obtain ⟨_,_,_,_,hab,ht,hw⟩ := two_large_test hd hn hr B C hne hb hc
  exact infinite_of_test hd hn hr hg hab ht hw

/-- Ordinary and angular means on the same law. -/
theorem two_large_dichotomy (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (B C : Fin d) (hne : B ≠ C) (hb : r ≤ n B) (hc : r ≤ n C) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  ⟨two_large hd hn hr hg B C hne hb hc,angular hd hn hr hg⟩

/-- Recovery of the known rank-two case. -/
theorem rank_two (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hg : GenericComplexIdentifiable n 2) :
    InfiniteMean n 2 :=
  two_large hd hn le_rfl hg ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp) (hn _) (hn _)

end RankCompetition.TR05
