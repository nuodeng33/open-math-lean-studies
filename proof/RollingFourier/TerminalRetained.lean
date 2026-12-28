module
public import RollingFourier.TerminalPackingBridge
public import RollingFourier.ActualReplay

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset WeightedSinc OriginalOuter CutRanks Variations Specialization ProjectiveSections
open scoped BigOperators
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

lemma retained_pair_packing_equal (S : Finset A) (x : A → ℕ) (z : ℕ) :
    Packing.atom (Pools.doubled (fun i : S => x i.val)) z =
      OriginalOuter.atom (prodWeight (retainedWeight S) (retainedWeight S))
        (fun p => (x p.1:ℤ)+(x p.2:ℤ)) z := by
  classical
  unfold Packing.atom
  rw [Pools.avg_pair]
  change (𝔼 i : S, 𝔼 j : S, if x i.val+x j.val=z then (1:ℝ) else 0) = _
  let f : A → A → ℝ := fun i j => if x i+x j=z then (1/(S.card:ℝ))^2 else 0
  have hf (g : A → ℝ) : (∑ i : A, if i ∈ S then g i else 0) = ∑ i : S, g i.val := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ S)=S from by ext i; simp,← sum_coe_sort]
  have H (i j : A) : (if (x i:ℤ)+(x j:ℤ)=(z:ℤ) then
       prodWeight (retainedWeight S) (retainedWeight S) (i,j) else 0) =
       if i ∈ S then (if j ∈ S then f i j else 0) else 0 := by
    have he : (x i:ℤ)+(x j:ℤ)=(z:ℤ) ↔ x i+x j=z := by
      constructor <;> intro h <;> exact_mod_cast h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hz : x i+x j=z <;>
      simp [prodWeight,retainedWeight,hi,hj,hz,he,f,pow_two]
  have hR : OriginalOuter.atom (prodWeight (retainedWeight S) (retainedWeight S))
      (fun p => (x p.1:ℤ)+(x p.2:ℤ)) z = ∑ i : S, ∑ j : S, f i.val j.val := by
    unfold OriginalOuter.atom
    rw [Fintype.sum_prod_type]
    simp_rw [H]
    have hi (i : A) : (∑ j : A, if i ∈ S then (if j ∈ S then f i j else 0) else 0) =
       if i ∈ S then (∑ j : S, f i j.val) else 0 := by
      by_cases h : i ∈ S
      · simpa [h] using hf (f i)
      · simp [h]
    simp_rw [hi,hf]
  rw [hR]
  simp_rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : x i.val+x j.val=z <;> simp [h,f,pow_two,div_eq_mul_inv]

variable {K : Type} [Field K] [CharZero K]

/-- Actual retained pivot membership at a reachable final prefix,
combined with the three rolling estimates, supplies the existing
TerminalTree obstruction on the actual uniform accepted law. -/
theorem rolling_terminal_obstruction {P : Route K} {k l r t start f m u d h a e : ℕ}
    (game : Branches (k+l) r (P.loss ⊤) P.old (Reached P)) (le : t≤k) (atCut : start≤k)
    {U : Finset ℕ} (plan : ∀ j∈U, start≤j ∧ j<k ∧ P.loss ⊤ j≤f)
    (s : Reach P start) (S : Finset A) (hp : 0<S.card) (x : A → ℕ)
    (hsrc : ∀ i∈S, x i∈s.val) (p ρ b w : ℝ) (pp : 0≤p)
    (hsmall : ∀ L : Finset ℤ, L.card≤f → setMass (retainedWeight S) (fun i => (x i:ℤ)) L≤(1:ℝ)/8)
    (hpair : ∀ v : ℤ, OriginalOuter.atom (prodWeight (retainedWeight S) (retainedWeight S))
      (fun ij => (x ij.1:ℤ)+(x ij.2:ℤ)) v≤p)
    (hcap : (∫ q in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier (retainedWeight S) (fun i => (x i:ℤ)) q‖^(2^(d+1):ℕ))≤ρ)
    (small : (16^(d+2)*m:ℕ)*p≤1/4) (few : f≤m) (size : 2*(16^(d+2)*m)≤U.card)
    (eco : TerminalTree.Economy d (16*(16*m)) u w)
    (ready : TerminalTests.Ready (k+l) r h m u ρ b w (TerminalTree.comparison d))
    (enough : 2*a≤m) (room : 2048*h^4*(3*h^2)≤a)
    (reserve : (k+2)*a+e≤(k+2)*(2*l+1))
    (budget : CutRanks.totalCost (k+l)≤r+(∑ j∈range t, P.loss ⊤ j)+e)
    (excess : 17*e<a^2) : False := by
  classical
  let : Nonempty S := ⟨⟨Classical.choose (card_pos.1 hp),Classical.choose_spec (card_pos.1 hp)⟩⟩
  have src : Pools.Ready (Reached P) start (fun i : S => x i.val) :=
    ⟨s.val,s.property.reached,fun i => hsrc i.val i.property⟩
  exact TerminalTree.obstruction game le atCut plan src (retained_terminal_light S hp x f hsmall)
    pp (fun v => by rw [retained_pair_packing_equal]; exact hpair _) small
    (fun v => (retained_packing_convolution S x (2^(d+1)) v).trans hcap)
    few size eco ready enough room reserve budget excess
end
end MultiplicationBudget.RollingFourier
