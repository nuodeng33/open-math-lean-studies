module

public import LogRank.CreditProtocol

/-! A coupling event of probability at least one half puts at
least one eighth of the reciprocal truncation rank in some fibre.
No diagonal or symmetry assumption on the event. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def event (L : Matrix X X ℝ) (S : X → Finset X) :=
  ∑ i, ∑ j ∈ S i, (L i j)^2

theorem event_split (A B : Matrix I I ℝ) (S : I → Finset I) :
    event A S ≤ 2*event B S + 2*mass (A-B) := by
  rw [event,event,mass_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => ((A-B) i j)^2)
    (subset_univ (S i)) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hh (by norm_num)) _)
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply]
  linarith only [sq_nonneg (A i j - 2*B i j)]

theorem event_low {b : ℝ} (S : I → Finset I) (u : I → ℝ)
    (h : Pᵀ = P) (he : P*P=P) (ha : ∀ i, ∑ j, (A j i)^2 ≤ u i)
    (hh : ∀ i, ∑ j ∈ S i, u j ≤ b) :
    event (P*A) S ≤ b * (P.rank:ℝ) := by
  have hm : mass P = (P.rank:ℝ) := by rw [mass,h,he,OrthogonalBound.trace P he]
  rw [← hm,mass_sum,Finset.mul_sum,event]
  apply sum_le_sum
  intro i _
  apply le_trans _ (mul_le_mul_of_nonneg_right (hh i) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j _
  have hu := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (P i) (A.col j)
  rw [Matrix.mul_apply,mul_comm (u j)]
  simp only [col_apply] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (ha j) (sum_nonneg fun _ _ => sq_nonneg _))

variable {L : Matrix X X ℝ} {S : X → Finset X}

theorem Bridge.event_bound (h : Bridge p t z L) (hp : Paths.Mass p)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hs : ∀ i, ∑ j ∈ S i, p j ≤ b)
    (d : ℕ) (hd : 0 < d) (hy : 8*t * (∑ i, p i * (z i ⬝ᵥ z i)) ≤ d) :
    event L S ≤ 2*b*((Fintype.card Z+1:ℝ)^d)+1/4 := by
  let M := projectorGram p z t d
  obtain ⟨U,h₁,h₂⟩ := projection M
  have hid : M*U*(M*U)=M*U := by rw [← Matrix.mul_assoc,h₂]
  have hr : ((M*U).rank:ℝ) ≤ (Fintype.card Z+1:ℝ)^d := by
    exact_mod_cast (rank_mul_le_left M U).trans (projector_rank p z t d)
  have hm := event_low S p h₁ hid (A := L) (fun i => (h.cols hp.1 i).le) hs
  have hh : (L*Lᵀ-M).PosSemidef := by
    rw [sym h.1,h.2]; exact projector_lower p z ht d
  have hd' := mass_project h₁ hid hh h₂
  rw [h.mass hp] at hd'
  have hl : 2*Angle.mass (L-M*U*L) ≤ 1/4 := by
    have hn : 0 < (d:ℝ) := by exact_mod_cast hd
    apply le_of_mul_le_mul_left _ hn
    unfold M at *
    linarith only [projector_tail hp z ht d,hy,mul_le_mul_of_nonneg_left hd' hn.le]
  rw [mul_assoc]
  exact (event_split L (M*U*L) S).trans (add_le_add (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hr hb)) (by norm_num)) hl)

theorem Bridge.large_event [Nonempty X] {d : ℕ} (h : Bridge (fair X) t z L)
    (ht : 0 ≤ t) (hd : affordable z t d) (hh : 1/2 ≤ event L S) :
    ∃ i, Fintype.card X ≤ 8 * (Fintype.card Z+1)^d * (S i).card := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (S i).card) univ_nonempty
  have hp := fair_law X
  let b := ((S i).card:ℝ) * (Fintype.card X:ℝ)⁻¹
  have hb : ∀ j, ∑ k ∈ S j, fair X k ≤ b := by
    intro j
    simp only [fair,sum_const,nsmul_eq_mul,b]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi j (mem_univ j)) (by positivity)
  have hu := h.event_bound hp ht (by unfold b; positivity) hb d hd.1 hd.2
  have hx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨i,?_⟩
  have h₀ : 1 ≤ (Fintype.card X:ℝ)⁻¹ * (8*(Fintype.card Z+1:ℝ)^d*(S i).card) := by
    unfold b at hu
    linarith only [hh,hu]
  rw [le_inv_mul_iff₀ hx,mul_one] at h₀
  exact_mod_cast h₀

end LogRank.Angle
