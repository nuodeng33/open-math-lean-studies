import RankCompetition.TR05.GrowthSolve
import RankCompetition.TR05.RowPacket
import RankCompetition.TR05.Grouped

/-!
A dimension-only criterion for TR-05. Write p for the dimension of one
affine tangent space and N for the tensor-space dimension. It covers
r + 2p - 3 ≤ ⌈N/p⌉. The last implication to divergence is for the induced
volume and the ordinary, unnormalized summand derivative.
-/

set_option autoImplicit false
noncomputable section
open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

def room (n : Fin d → ℕ) (r : ℕ) :=
  (r - 2 + 2 * (∑ i, (n i - 1))) * ((∑ i, (n i - 1)) + 1) < ∏ i, n i

namespace Pair.Block

theorem stationary_test (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hs : room n r) :
    ∃ (p : Entry n) (a b : Fin r) (x : Space p r),
      a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,hr⟩
  have hab : a ≠ b := by simp [a,b]
  let H := labels a b hab
  have h : 2 + H.s.card = r := ord_card hab
  obtain ⟨y,hy⟩ := Growth.resolves p (S:=univ) H hn (by simpa using hd) (by
    rw [Growth.Height,card_coord,card_cell,show H.s.card = r - 2 by omega]
    exact hs)
  let t (i : Fin r) : ℝ := if i ∈ ordinary a b then 1 else 0
  let w := pack univ p y 0 t
  refine ⟨p,a,b,w,hab,?_,?_⟩
  · change t a = 0
    simp [t,ordinary]
  · intro v ht hv
    have hh := zero_packet hab w v
      (by simp [w,t,ordinary]) (by intro i hi; simp [w,t,hi]) hv
    rw [show read univ w = y from read_pack ..] at hh
    obtain ⟨hp,ho⟩ := hy _ _ hh
    exact univoque ht hp ho

end Pair.Block

/-- Ordinary divergence in every format within the stated dimension bound. -/
theorem stationary (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hs : room n r) : InfiniteMean n r := by
  obtain ⟨_,_,_,_,hne,ht,hw⟩ := Pair.Block.stationary_test hd hn hr hs
  exact Pair.infinite_of_test hd hn hr hg hne ht hw

theorem stationary_dichotomy (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hs : room n r) : InfiniteMean n r ∧ FiniteAngularMean n r :=
  ⟨stationary hd hn hr hg hs,Pair.angular hd hn hr hg⟩

end RankCompetition.TR05
