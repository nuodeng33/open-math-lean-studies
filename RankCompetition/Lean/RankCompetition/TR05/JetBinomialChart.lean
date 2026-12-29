module

public import RankCompetition.TR05.JetBinomialRow
public import RankCompetition.TR05.JetIndependent

/-!
Each row records the native coefficients of a single path in the affine chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
namespace RankCompetition.TR05.Jet.Binomial

open Radix
variable {d a h k b t p B M : ℕ} {m : Fin a → ℕ} {π : Fin h → Fin a}
variable {w : Fin h → ℕ} {rows : List (List (Fin h))}
open Polynomial RankCompetition.TR05.Group
open scoped Classical

variable {K Q : Type} [Fintype K] [DecidableEq K] (H : Chart K Q)
    (e : Fin h ≃ K) (w : Fin h → ℕ)

def curve (e : Fin h ≃ K) (w : Fin h → ℕ) (_ : Unit) (i : K) : ℝ[X] :=
  (X+1)^(w (e.symm i))

omit [Fintype K] in
theorem angle_read (q : Q) {s : Finset (Fin h)} (hs : H.mask q = s.map e.toEmbedding)
    (i : Fin h) (hi : i ∈ s) (j : Fin t) :
    term (anglePoly H.mask (curve e w ()) (e i)) j.val q =
      (((∑ z ∈ s,w z)-w i).choose j.val : ℝ) := by
  have hn : e i ∈ s.map e.toEmbedding := mem_map.mpr ⟨i,hi,rfl⟩
  have hu : (s.map e.toEmbedding).erase (e i) = (s.erase i).map e.toEmbedding := by
    ext v
    obtain ⟨k,rfl⟩ := e.surjective v
    simp [mem_erase]
  have ht : (∑ z ∈ s, w z)-w i = ∑ z ∈ s.erase i, w z := by
    rw [← add_sum_erase s w hi,Nat.add_sub_cancel_left]
  rw [term,anglePoly,hs,ite_eq_left hn,hu,prod_map,ht]
  simp only [curve,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  rw [Finset.prod_pow_eq_pow_sum,coeff_X_add_one_pow]

theorem angular_sum (q : Q) {s : Finset (Fin h)} (hs : H.mask q = s.map e.toEmbedding)
    (v : K → Fin t → ℝ) :
    (∑ i : K, ∑ j : Fin t, v i j * term (anglePoly H.mask (curve e w ()) i) j.val q) =
      equation w s (fun i => v (e i)) := by
  rw [← Equiv.sum_comp e (fun i => ∑ j : Fin t,
      v i j * term (anglePoly H.mask (curve e w ()) i) j.val q)]
  refine (sum_subset (subset_univ s) (fun i _ hi => ?_)).symm.trans ?_
  · have he : e i ∉ H.mask q := by rw [hs];simp [hi]
    simp [term,anglePoly,he]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  rw [angle_read H e w q hs i hi,mul_comm]

theorem one_block (hc : Clear w t rows)
    (hr : ∀ s ∈ rows, ∃ q, H.mask q = s.toFinset.map e.toEmbedding) :
    FullFrame H (fun _ : Unit => t) := by
  refine ⟨curve e w,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro l hl
  have at_q (q : Q) :
      l ⟨(),none⟩ * term (basePoly H.mask (curve e w ())) 0 q +
      ∑ i : K, ∑ j : Fin t, l ⟨(),some (i,j)⟩ *
        term (anglePoly H.mask (curve e w ()) i) j.val q = 0 := by
    have h := congrFun hl q
    rw [Finset.sum_apply,Fintype.sum_sigma,Fintype.sum_unique,Fintype.sum_option,
      Fintype.sum_prod_type] at h
    exact h
  have hp : l ⟨(),none⟩ = 0 := by
    have h := at_q H.pivot
    simpa [term,anglePoly,basePoly,H.empty] using h
  have hx := hc (fun i j => l ⟨(),some (e i,j)⟩) (by
    intro s hs
    obtain ⟨q,hq⟩ := hr s hs
    have hv := at_q q
    rw [hp,zero_mul,zero_add] at hv
    exact (angular_sum H e w q hq (fun i j => l ⟨(),some (i,j)⟩)).symm.trans hv)
  rintro ⟨_,_|⟨k,j⟩⟩
  · exact hp
  obtain ⟨i,rfl⟩ := e.surjective k
  exact congrFun (congrFun hx i) j

end RankCompetition.TR05.Jet.Binomial
