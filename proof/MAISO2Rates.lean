module

public import MAISO2LogSearch

@[expose] public section

/-! §3 in full sample-complexity form. This is a statement about
the *least* natural adaptive budget. Both constants and the cutoff
are independent of the two noise parameters. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

open MAIS.O2.Sparse
variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε α h lam L d Z : ℝ}


variable {ρ : ℝ}

theorem robust_upper (hn' : active N) (ha : hardAnchors N A lam) (hn : normalized N A)
    (hi : local_id N A L d) (hd : 0 < d)
    (hZ : 0 < Z) (hW : ∀ b, (Fintype.card (W b):ℝ) ≤ Z)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1) (he : 0 < ε)
    (he' : ε ≤ Real.exp (-1)) (he'' : ε ≤ 8*inverseConst Z L d)
    (hm : 2*(tests P W:ℝ)*(16*inverseConst Z L d+3)*ε ≤ 1)
    (hd' : 0 ≤ δ) (hg : 1024*inverseConst Z L d*δ/α ≤ ε)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) :
    ∃ n : ℕ, R (experiment N A δ) ζ n ≤ ε ∧
      (n:ℝ)*(1-2*ζ)^2 ≤ 73*(tests P W:ℝ)*Real.log (1/ε) := by
  have hT := inverse_pos hZ L d
  have hb : 0 < 1-2*ζ := by linarith [hz.2]
  have bu : 1-2*ζ ≤ 1 := by linarith [hz.1]
  let h := ε/(8*inverseConst Z L d)
  have h1 : 0 < h := by unfold h; positivity
  have h2 : h ≤ 1 := (div_le_one (by positivity : 0 < 8*inverseConst Z L d)).mpr he''
  have h3 : 128*δ ≤ α*h := by
    unfold h
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < 8*inverseConst Z L d)).mpr
    linarith only [(div_le_iff₀ hα).mp hg]
  refine ⟨_,(robust_mesh hn' ha hn hi hd hZ hW hα hu hl h1 h2 hd' h3 hz
    (comparisons (1-2*ζ) ε)).trans (decay_bins hb bu he he' hT _ hm),?_⟩
  rw [Nat.cast_mul,mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left (comparisons_bound hb bu he he').1
    (Nat.cast_nonneg (α:=ℝ) (tests P W))]

#print axioms robust_upper

theorem robust_rates (ha : hardAnchors N A lam) (hn : normalized N A)
    (hi : local_id N A L d) (hd : 0 < d)
    (hZ : 0 < Z) (hW : ∀ b, (Fintype.card (W b):ℝ) ≤ Z)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1)
    (hs : hasSegment N ρ) (hρ : 0 < ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ δ : ℝ, 0 ≤ δ → 1024*inverseConst Z L d*δ/α ≤ ε →
      ∀ ζ ∈ Ico (0:ℝ) (1/2), ∃ n : ℕ,
        IsLeast {n : ℕ | R (experiment N A δ) ζ n ≤ ε} n ∧
        Real.log (1/ε)/2 ≤ n*(1-2*ζ)^2 ∧
        (n:ℝ)*(1-2*ζ)^2 ≤ 73*(tests P W:ℝ)*Real.log (1/ε) := by
  have hT := inverse_pos hZ L d
  let C : ℝ := 2*(tests P W:ℝ)*(16*inverseConst Z L d+3)
  have hc : 0 ≤ C := by unfold C; positivity
  have hp : 0 < C+1 := by linarith
  let ε₀ := min (min (Real.exp (-1)) (8*inverseConst Z L d)) (min ((ρ/16)^2) (1/(C+1)))
  refine ⟨ε₀,by unfold ε₀;positivity,?_⟩
  intro ε he δ hd' hg ζ hz
  obtain ⟨⟨he₁,he₂⟩,he₃,he₄⟩ := (show
    (ε ≤ Real.exp (-1) ∧ ε ≤ 8*inverseConst Z L d) ∧ ε ≤ (ρ/16)^2 ∧ ε ≤ 1/(C+1) by
    simpa only [ε₀,le_min_iff] using he.2)
  have hm : C*ε ≤ 1 := by linarith only [(le_div_iff₀ hp).mp he₄,he.1]
  have ha' : active N := by
    obtain ⟨i,j,x,_,hx⟩ := hs
    exact ⟨i,x,hx x (fun _ _ => rfl) le_rfl (by linarith)⟩
  obtain ⟨m,hm',hmb⟩ := robust_upper ha' ha hn hi hd hZ hW hα hu hl he.1 he₁ he₂ hm hd' hg hz
  have hu' : ∃ n : ℕ, R (experiment N A δ) ζ n ≤ ε := ⟨m,hm'⟩
  exact ⟨Nat.find hu',⟨Nat.find_spec hu',fun _ h => Nat.find_min' hu' h⟩,
    robust_lower hs hρ hd' hz he.1 he₃ (Nat.find_spec hu'),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' hu' hm'))
      (sq_nonneg (1-2*ζ))).trans hmb⟩

#print axioms robust_rates

end
end MAIS.O2.Radius
