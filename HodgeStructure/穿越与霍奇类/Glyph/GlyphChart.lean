import GlyphSupport

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}
def vanishes (M : List (I → ℤ)) (t : I → ℤ) : Prop :=
  ∀ a ∈ M, dot a t = 0
def dependent (M : List (I → ℤ)) (s : Set I) : Prop :=
  ∃ t, uses s t ∧ vanishes M t
def loopless (M : List (I → ℤ)) : Prop :=
  ∀ i, ∃ a ∈ M, a i ≠ 0

theorem chart (M : List (I → ℤ)) :
    ∃ u : I → ℤ, (∀ t, vanishes M t → dot u t = 0) ∧
      ∀ i, u i = 0 → ∀ a ∈ M, a i = 0 := by
  induction M with
  | nil =>
    refine ⟨0,?_,?_⟩
    · intros
      simp [dot]
    · simp
  | cons a M ih =>
    obtain ⟨u,hu,hz⟩ := ih
    obtain ⟨A,hA⟩ := Finite.bddAbove_range (fun i => |a i|)
    let H := 2*max A 0 + 1
    refine ⟨fun i => H * u i + 2 * a i,?_,?_⟩
    · intro t ht
      have h1 : vanishes M t := fun b h => ht b (List.mem_cons_of_mem _ h)
      have eq : dot (fun i => H * u i + 2 * a i) t = H * dot u t + 2 * dot a t := by
        simp only [dot,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      rw [eq,hu t h1,ht a List.mem_cons_self]
      ring
    · intro i hi b hb
      have h : |a i| ≤ A := hA ⟨i,rfl⟩
      obtain ⟨h0,h1⟩ := noCancellations (H:=H) (x:=u i) (y:=a i)
        (by unfold H; omega) (by unfold H; omega) hi
      rcases List.mem_cons.mp hb with rfl|h'
      · exact h1
      · exact hz i h0 b h'

theorem chartNonzero (hm : loopless M) :
    ∃ u : I → ℤ, (∀ t, vanishes M t → dot u t = 0) ∧ ∀ i, u i ≠ 0 := by
  obtain ⟨u,hu,hz⟩ := chart M
  refine ⟨u,hu,?_⟩
  intro i hi
  obtain ⟨a,ha,h⟩ := hm i
  exact h (hz i hi a ha)

theorem commonProduct (u : I → ℤ) (hu : ∀ i, u i ≠ 0) :
    ∃ (D : ℤ) (v : I → ℤ), D ≠ 0 ∧ (∀ i, u i * v i = D) ∧ ∀ i, v i ≠ 0 := by
  classical
  let D := ∏ i, u i
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hu i)
  have h (i : I) : ∃ x, D = u i * x := dvd_prod_of_mem u (mem_univ i)
  choose v hv using h
  refine ⟨D,v,hD,fun i => (hv i).symm,?_⟩
  intro i hi
  exact hD (by rw [hv i,hi,mul_zero])

end
end FiniteHodge
