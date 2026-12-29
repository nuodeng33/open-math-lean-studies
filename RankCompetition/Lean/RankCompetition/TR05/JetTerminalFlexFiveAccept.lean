module

public import RankCompetition.TR05.JetTerminalFlexFourMix

/-!
A row may have no primary destinations when its terminal width is already
large enough. This includes the short exceptional lists.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

/-- The scalar data are source length, terminal length, primary cost and
total right occupancy at the terminal receiver. -/
def Accept (B C r n j w s : ℕ) : Prop :=
  let k := B-j
  let u := n-1-w
  let m := r-n-s
  0 < n ∧ n < B ∧ n+s ≤ r ∧ w+1 ≤ n ∧ k ≤ B-(n-u) ∧ u < k ∧
    (u=0 ∨ n ≤ C-s ∨ k+u ≤ n ∨ (k ≤ n-u+1 ∧ n ≤ m+1)) ∧
    Four.fee n u + m ≤ k*(C-s)

instance (B C r n j w s : ℕ) : Decidable (Accept B C r n j w s) := by
  unfold Accept
  infer_instance

theorem Accept.mono {C' : ℕ} (h : Accept B C r n j w s) (hc : C ≤ C') :
    Accept B C' r n j w s := by
  unfold Accept at h ⊢
  dsimp only at h ⊢
  obtain ⟨hn,hb,hs,hw,hf,hu,hl,hp⟩ := h
  exact ⟨hn,hb,hs,hw,hf,hu,by omega,hp.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem pack {I : Type} [Fintype I] (D : Net I) (hc : ∑ i, D.n i = r)
    (hr : Fintype.card I < r) (hd : ∀ i, D.f i ≠ i) (ho : ∀ i, i ∉ D.F i)
    (hf : ∀ i, D.f i ∉ D.F i)
    (h : ∀ i, Accept B C r (D.n i) (D.n (D.f i)) (D.cost B i)
      (D.n (D.f i)+D.slots i)) : D.Flexible B C r := by
  let M (i : I) := r-D.n i-(D.n (D.f i)+D.slots i)
  have hg (i) : D.gap C i = C-(D.n (D.f i)+D.slots i) := by unfold Net.gap; omega
  have hm (i) : (∑ t ∈ (D.busy i)ᶜ, D.n t) = M i := by
    apply Four.idle_eq D i (hd i) (hf i) (ho _)
    have := (h i).2.2.1
    unfold M
    omega
  have hpay (i) :
      Four.fee (D.n i) (D.rem B i)+M i ≤ (B-D.n (D.f i))*D.gap C i := by
    rw [hg]
    exact (h i).2.2.2.2.2.2.2
  have hs (i) : D.n (D.f i)+D.slots i ≤ C := by
    have ht := hpay i
    have hp := (h i).1
    have hx : 0 < Four.fee (D.n i) (D.rem B i) := by unfold Four.fee; split <;> omega
    by_contra! he
    rw [hg, show C-(D.n (D.f i)+D.slots i)=0 by omega,mul_zero] at ht
    omega
  have hlow (i) : B-D.n (D.f i) ≤ D.low B i := (h i).2.2.2.2.1
  refine ⟨hc,hr,fun i => (h i).1,fun i => (h i).2.1,hd,ho,hf,hs,
    fun i => (h i).2.2.2.1,fun i => .inr (hlow i),?_,?_,?_⟩
  · intro i hu
    have ht := hpay i
    rw [Four.fee,ite_eq_left hu] at ht
    rw [min_eq_left (hlow i)]
    omega
  · intro i hu
    have hk : D.rem B i < B-D.n (D.f i) := (h i).2.2.2.2.2.1
    have hl := (h i).2.2.2.2.2.2.1
    change D.rem B i = 0 ∨ _ ∨ _ at hl
    rcases hl with hz|hz|hz
    · exact (hu.ne' hz).elim
    · have ht := hpay i
      rw [Four.fee, ite_eq_right hu.ne'] at ht
      exact ⟨_,le_rfl,hlow i,hk,by omega,.inr ((hg i).symm ▸ hz)⟩
    obtain ⟨l,hl,he,ht,h'⟩ := Four.lift hu hk hz (hpay i)
    exact ⟨l,hl,hl.trans (hlow i),he,ht,h'⟩
  · intro i
    have ht := hpay i
    have hp := (h i).1
    have he : Four.fee (D.n i) (D.rem B i) =
        D.n i*D.rem B i+1+D.slack B i := by
      unfold Four.fee Net.slack
      split
      · rename_i h₀
        rw [h₀,mul_zero]
        omega
      · omega
    have := hs i
    have hl : C-D.n (D.f i) = D.slots i+D.gap C i := by unfold Net.gap; omega
    have h₀ := congrArg ((B-D.n (D.f i))*·) hl
    rw [mul_add] at h₀
    have h₁ : (B-D.n (D.f i))*(C-D.n (D.f i)) ≤ B*C :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    rw [Net.charge, hm]
    dsimp only [Net.price]
    omega

end Five

end RankCompetition.TR05.Jet.Terminal
