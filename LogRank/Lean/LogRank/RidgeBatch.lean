module

public import LogRank.RidgePolynomial

/-! Descent from shared polynomial parameters to a fixed subspace.
The free coefficient vector for a single readout is not counted as a
parameter. Neither those vectors nor the parameters must be bounded. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Ridge
open Matrix Finset MvPolynomial

variable {ι I J T : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [Fintype T] [Nonempty T] [Fintype ι] {n k d m K D : ℕ} {R ε : ℝ}

/-- Membership in the range at each position, with the same setting x. -/
def Match (u : Fin n → T → I → ℝ) (B : Fin n → Matrix I J (MvPolynomial ι ℝ))
    (v : Fin n → T) : Prop :=
  ∃ x : ι → ℝ, ∀ i, ∃ a : J → ℝ, dictionary (B i) x *ᵥ a = u i (v i)

open scoped Classical in
def near (u : T → I → ℝ) (A : Matrix I J ℝ) (ε : ℝ) : Finset T :=
  univ.filter fun y => ∃ a : J → ℝ, ∀ j, |u y j - (A *ᵥ a) j| < ε

omit [Fintype I] [DecidableEq I] [Nonempty T] in
theorem mem_near {u : T → I → ℝ} {A : Matrix I J ℝ} {y : T} :
    y ∈ near u A ε ↔ ∃ a : J → ℝ, ∀ j, |u y j - (A *ᵥ a) j| < ε := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ y,h⟩⟩

/-- A successful batch of targets is charged only for the dimension of
its score functions and the reciprocal frequency of success, in each
case taking the n-th root. -/
theorem batch_descent (u : Fin n → T → I → ℝ)
    (B : Fin n → Matrix I J (MvPolynomial ι ℝ))
    (hd : ∀ i j l, (B i j l).totalDegree ≤ d)
    (hR : 1 ≤ R) (hu : ∀ i y, u i y ⬝ᵥ u i y ≤ R)
    (hn : 0 < n) (hk : 0 < K) (hD : 0 < D)
    (hcost : (n*(m*(Fintype.card I*(2*d)))+1)^Fintype.card ι ≤ D^n)
    (he : 0 < ε) (hm : (k:ℝ)*R ≤ (m:ℝ)*ε^2)
    (hc : 4*K*D ≤ 2^k)
    (S : Finset (Fin n → T)) (hs : Fintype.card T ^ n ≤ K^n*S.card)
    (hf : ∀ v ∈ S, Match u B v) :
    ∃ (i : Fin n) (x : ι → ℝ), Fintype.card T ≤
      4*K*D*(near (u i) (dictionary (B i) x) ε).card := by
  classical
  choose x hx using fun v : ↥S => hf v.val v.property
  choose a ha using hx
  let A (v : ↥S) (i : Fin n) := dictionary (B i) (x v)
  obtain ⟨t,_,hpass⟩ := common_scale (fun z : ↥S × Fin n => A z.1 z.2)
    (fun z => u z.2 (z.1.val z.2)) (fun z => a z.1 z.2) hR
    (fun _ => hu _ _) (fun z => ha z.1 z.2) m
  let w (v : ↥S) (i : Fin n) (y : T) := score (t • A v i) (u i y) R m
  have hr : (Scores.batch w).rank ≤ D^n := by
    have h := score_rank u (fun i => (C t : MvPolynomial ι ℝ) • B i) x R m
      (fun i => scaled_degree _ _ (hd i))
    simp only [scaled_dictionary] at h
    exact h.trans hcost
  have hpos := zero_lt_one.trans_le hR
  let G (v : ↥S) (i : Fin n) := near (u i) (A v i) ε
  have hw (v : ↥S) (i : Fin n) (y : T) : 0 ≤ w v i y ∧ w v i y ≤ 1 :=
    score_bounds _ _ hpos (hu i y) m
  have hhi (v : Fin n → T) (hv : v ∈ S) :
      ∃ z, (1/2:ℝ)^n ≤ |Scores.batch w z v| := by
    let z : ↥S := ⟨v,hv⟩
    refine ⟨z,le_trans ?_ (le_abs_self _)⟩
    change _ ≤ ∏ i, w z i (v i)
    rw [show (1/2:ℝ)^n = ∏ _i : Fin n, (1/2:ℝ) by rw [prod_const,card_univ,Fintype.card_fin]]
    exact prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hpass (z,i))
  have hlo (v : ↥S) (i : Fin n) (y : T) (hy : y ∉ G v i) :
      |w v i y| ≤ 1/(4*K*D:ℝ) := by
    rw [abs_of_nonneg (hw v i y).1]
    apply le_trans _ (one_div_le_one_div_of_le (by positivity)
      (show (4*K*D:ℝ) ≤ 2^k by exact_mod_cast hc))
    by_contra! h
    obtain ⟨b,hb⟩ := fit_of_score _ _ hpos (hu i y) he hm h
    apply hy
    apply mem_near.mpr
    exact ⟨t • b,fun j => by simpa only [smul_mulVec,mulVec_smul] using hb j⟩
  obtain ⟨v,i,hh⟩ := Scores.extract w hn hk hD hr S hs hhi G
    (fun v i y => (abs_of_nonneg (hw v i y).1).trans_le (hw v i y).2) hlo
  exact ⟨i,x v,hh⟩

end LogRank.Ridge
