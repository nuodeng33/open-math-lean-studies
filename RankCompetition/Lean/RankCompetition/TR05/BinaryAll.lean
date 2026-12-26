import RankCompetition.TR05.CubeTransfer
import RankCompetition.TR05.CubeTop
import RankCompetition.TR05.CubeArithmetic
import RankCompetition.TR05.HighFormats
import RankCompetition.TR05.Nine

/-!
The ordinary and angular mean dichotomy for every binary format and,
more generally, every format up to the binary dimension bound at
the same order. The rank hypothesis is the one in the original problem.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

namespace Pair.Block

theorem binary_test (hd : 7 ≤ d) (hl : d ≤ 13) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hk : r*(d+1) ≤ 2^d) :
    ∃ (p : Entry n) (a b : Fin r) (x : Space p r),
      a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,hr⟩
  have hab : a ≠ b := by simp [a,b]
  let H := labels a b hab
  have h : 2 + H.s.card = r := ord_card hab
  have hh : r ≤ 2^d/(d+1) := (Nat.le_div_iff_mul_le (by omega)).mpr hk
  obtain ⟨y,hy⟩ := Binary.enlarge p (by omega) hn (Binary.top hd hl) H (by omega)
  let t (i : Fin r) : ℝ := if i ∈ ordinary a b then 1 else 0
  let w := pack univ p y 0 t
  refine ⟨p,a,b,w,hab,?_,?_⟩
  · change t a = 0; simp [t,ordinary]
  intro v ht hv
  have hw := zero_packet hab w v
    (by simp [w,t,ordinary]) (by intro i hi; simp [w,t,hi]) hv
  rw [show read univ w = y from read_pack ..] at hw
  obtain ⟨hp,ho⟩ := hy _ _ hw
  exact univoque ht hp ho

end Pair.Block

theorem binary_range (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hk : r*(d+1) ≤ 2^d) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases hu : 14 ≤ d
  · by_cases he : ∃ i, r ≤ n i
    · obtain ⟨i,hi⟩ := he
      exact one_large_dichotomy hd hn hr hg i hi
    push Not at he
    exact paired hd hn hr hg (Binary.larger_modes hu hk hn (fun i => (he i).le)
      (paired_budget hr (high_binary_count d hu) (by rwa [add_comm 1])))
  by_cases hl : 7 ≤ d
  · obtain ⟨_,_,_,_,ha,ht,hw⟩ := Pair.Block.binary_test hl (by omega) hn hr hk
    exact ⟨Pair.infinite_of_test hd hn hr hg ha ht hw,Pair.angular hd hn hr hg⟩
  apply through_nine_dichotomy hd hn hr hg
  interval_cases d <;> norm_num at hk <;> omega

/-- All admissible tensor ranks, with no exceptional order or parity. -/
theorem binary_all (hd : 3 ≤ d) (hn : ∀ i, n i = 2) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have h₂ : ∀ i, 2 ≤ n i := fun i => (hn i).ge
  apply binary_range hd h₂ hr hg
  simpa [hn,add_comm 1] using ambient hd h₂ hr hg

end RankCompetition.TR05
