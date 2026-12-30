import KSFullOuterRows
import Mathlib.LinearAlgebra.Matrix.Rank

namespace KSOuter
open KSSeed Finset
open scoped Matrix
noncomputable section

variable {B I : Type*} [Fintype B]

def Q (R : I → B → ℤ) : Matrix I B ℚ := Matrix.of fun i b => R i b

theorem clearVector (v : B → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : B → ℤ, ∀ j, (w j:ℚ)=n*v j := by
  let n := ∏ i, (v i).den
  have p : 0 < n := prod_pos fun _ _ => Rat.den_pos _
  have h (j : B) : ∃ w : ℤ, (w:ℚ)=n*v j := by
    obtain ⟨a,ha⟩ : (v j).den ∣ n := dvd_prod_of_mem (fun i => (v i).den) (mem_univ j)
    refine ⟨(a:ℤ)*(v j).num,?_⟩
    rw [ha]
    push_cast
    rw [mul_comm _ (a:ℚ),mul_assoc,Rat.den_mul_eq_num]
  choose w e using h
  exact ⟨n,p,w,e⟩

theorem cleared (R : I → B → ℤ) (v : B → ℚ) (w : B → ℤ)
    (n : ℕ) (h : ∀ j, (w j:ℚ) = n*v j) (i : I) :
    (coeff (R i) w:ℚ) = n*((Q R *ᵥ v) i) := by
  simp only [coeff,Int.cast_sum,Int.cast_mul,Matrix.mulVec,Q,Matrix.of_apply,dotProduct,mul_sum,h]
  exact sum_congr rfl fun _ _ => by ring

theorem fromSurjective (R : I → B → ℤ) (h : Function.Surjective (Q R).mulVec) :
    Nonempty (DualRows R) := by
  classical
  choose p hp using fun i : I => h (Pi.single i 1)
  choose n hn c hc using fun i => clearVector (p i)
  refine ⟨⟨c,n,hn,?_,?_⟩⟩
  · intro i
    have e := cleared R _ _ _ (hc i) i
    rw [hp,Pi.single_eq_same,mul_one] at e
    exact_mod_cast e
  intro i j hij
  have e := cleared R _ _ _ (hc i) j
  rw [hp,Pi.single_eq_of_ne hij,mul_zero] at e
  exact_mod_cast e

theorem fromIndependent (R : I → B → ℤ) (h : LinearIndependent ℚ (Q R).row) :
    Nonempty (DualRows R) := fromSurjective R h.mulVec_surjective

variable [Fintype I] [DecidableEq I]

def SimpleFamily (R : I → B → ℤ) : Prop :=
  ∀ (m : I → LatticeMap) (z : I → Pair) (b : I → Bool)
    (H : AddSubgroup (Lattice B)) [Finite (Lattice B ⧸ H)]
    (φ : H → Ambient B → ℂ) (G : Ambient B → Tensor I),
    Twisted (fun j => slot (R j) (m j) (z j) (b j)) H φ G →
      ∃ c : ℂ, ∀ x, G x = c • (1:Tensor I)

theorem dualSimple {R : I → B → ℤ} (s : DualRows R) : SimpleFamily R :=
  fun m z b H _ φ G p => separateRows R s m z b H φ G p

theorem independentSimple (R : I → B → ℤ) (h : LinearIndependent ℚ (Q R).row) :
    SimpleFamily R := by
  obtain ⟨s⟩ := fromIndependent R h
  exact dualSimple s

theorem fullRankSimple (R : I → B → ℤ) (r : (Q R).rank = Fintype.card I) :
    SimpleFamily R := by
  obtain ⟨s⟩ := fromSurjective R (Matrix.mulVec_surjective_iff_rank_eq_card.mpr r)
  exact dualSimple s

end
end KSOuter