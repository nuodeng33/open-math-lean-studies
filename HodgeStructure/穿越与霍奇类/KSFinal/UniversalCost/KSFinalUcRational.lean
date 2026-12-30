import KSFinalUcCircle

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

open SpectralMenu

theorem one_mix (A : Finset (Tag r)) (ε : ℝ) :
    Covers (mixed (ringTable A) ε) 1 ↔ (A.card:ℝ)/(r+2)≤ε := by
  rw [one_cover]
  constructor
  · rintro ⟨d,hd⟩
    have he : (∑ i,loss d (ringTable A i))≤∑ _i : Tag r,ε :=
      Finset.sum_le_sum fun i _ => hd i
    rw [average,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    rw [div_le_iff₀ (by positivity : (0:ℝ)<r+2),mul_comm ε]
    push_cast at he
    exact he
  intro h
  exact ⟨evenMix r,fun i => (even_loss A i).le.trans h⟩

theorem threshold (h : Team r W) (A : Finset (Tag r)) (ha : A.card<r+2) (ε : ℝ) :
    (∃ p : Price (r+2), ∀ i, physical W (r+2) (ringTable A) ε p i) ↔
      (A.card:ℝ)/(r+2)≤ε := by
  have ht (i) : total (ringTable A i)≤r+2 := (ring_sum A i).le.trans ha.le
  rw [← one_cover,cover_game h ht,one_mix]

theorem single_intrinsic (h : Team r W) (A : Finset (Tag r)) (ha : A.card<r+2) (ε : ℝ) :
    Intrinsic (physical W (r+2) (ringTable A) ε) 1
      (if (A.card:ℝ)/(r+2)≤ε then 0 else 1) := by
  have ht (i) : total (ringTable A i)≤r+2 := (ring_sum A i).le.trans ha.le
  have : Nonempty (Price (r+2)) := SurfaceBridge.inhabited _
  exact intrinsic_of_iff _ (by omega) Nat.one_pos (incidence _ _ _ ε)
    ((cover_game h ht).trans (one_mix A ε))

/-- In a single fixed dyadic degree, with one common length and cost,
    all subunit multiples of 1/k occur as one-price loss thresholds. -/
theorem whole_grid (r u : ℕ) (hu : u<r+2) :
    ∃ S : Tag r→Word,
      (∀ i,(S i).card=8*(r+2) ∧ (∀ x∈S i,live (r+2) x) ∧ allSigns (r+2) (S i) ∧
        Function.Injective (conjugate (r+2) (S i)) ∧ Best (r+2) (S i) (2*(r+2)-1)) ∧
      ∀ ε : ℝ, ((∃ p : Price (r+2), ∀ i, close p ε (S i) (2*(r+2)-1)) ↔
        (u:ℝ)/(r+2)≤ε) ∧
        Intrinsic (accepts (r+2) S (fun _ => 2*(r+2)-1) ε) 1
          (if (u:ℝ)/(r+2)≤ε then 0 else 1) := by
  obtain ⟨A,_,he⟩ := Finset.exists_subset_card_eq
    (s:=(Finset.univ : Finset (Tag r))) (n:=u) (by simp [Tag];omega)
  have ha : A.card<r+2 := he.trans_lt hu
  obtain ⟨W,h⟩ := team_exists r
  have ht (i) : total (ringTable A i)≤r+2 := (ring_sum A i).le.trans ha.le
  let S := fun i => target W (r+2) (ringTable A i)
  have hp : price r (r+2)=2*(r+2)-1 := by unfold price;omega
  refine ⟨S,?_,?_⟩
  · intro i
    obtain ⟨he,hs,hg,hb⟩ := form h ht (ring_zero A ha) i
    have jl : size r (r+2)=8*(r+2) := by unfold size;omega
    exact ⟨he.trans jl,hs,hg,injective h _ _,by rw [← hp];exact hb⟩
  intro ε
  have hc := threshold h A ha ε
  have hs := single_intrinsic h A ha ε
  rw [he] at hc hs
  rw [← hp]
  exact ⟨hc,hs⟩

end UniversalCost
end
end KSFinal
