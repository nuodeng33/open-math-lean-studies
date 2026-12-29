module

public import LogRank.JointPickDensity

/-! Optimize on a single rectangle and a single color. Later restrictions of either factor are compared to this same choice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {t L s ε θ : ℝ}

variable {f : X → Y → Bool} {w : Bool} {S U : Finset X} {T V : Finset Y} {p : ℝ}
open Moment

variable [Fintype I] [Fintype J] {z : Matrix X I ℝ} {v : Matrix Y J ℝ}

open StatePick (merit view avg_bounded avg_rank log_scale from_log)

def score (f : X → Y → Bool) (z : Matrix X I ℝ) (v : Matrix Y J ℝ)
    (t L s : ℝ) (w : Bool) (S : Finset X) (T : Finset Y) : ℝ :=
  merit z t S + merit v t T - L*log (rate f w S T+s)

def Best (f : X → Y → Bool) (z : Matrix X I ℝ) (v : Matrix Y J ℝ)
    (t L s : ℝ) (w : Bool) (S : Finset X) (T : Finset Y) : Prop :=
  ∀ (w' : Bool), ∀ U ⊆ S, ∀ V ⊆ T, U.Nonempty → V.Nonempty →
    score f z v t L s w' U V ≤ score f z v t L s w S T

theorem select_any (M : Bool → Finset X → Finset Y → ℝ)
    (hs : S.Nonempty) (ht : T.Nonempty) :
    ∃ w U V, U ⊆ S ∧ V ⊆ T ∧ U.Nonempty ∧ V.Nonempty ∧
      ∀ b, ∀ A ⊆ S, ∀ B ⊆ T, A.Nonempty → B.Nonempty → M b A B ≤ M w U V := by
  let F := fun e : Bool × Finset X × Finset Y => M e.1 e.2.1 e.2.2
  let H := ((univ : Finset Bool) ×ˢ (S.powerset ×ˢ T.powerset)).filter
    fun x => x.2.1.Nonempty ∧ x.2.2.Nonempty
  have he (b : Bool) (U : Finset X) (V : Finset Y) :
      (b,U,V) ∈ H ↔ (U ⊆ S ∧ V ⊆ T) ∧ U.Nonempty ∧ V.Nonempty := by simp [H]
  obtain ⟨⟨w,U,V⟩,hm,hmx⟩ := exists_max_image H F
    ⟨(true,S,T),(he true S T).mpr ⟨⟨Subset.rfl,Subset.rfl⟩,hs,ht⟩⟩
  obtain ⟨⟨ha,hb⟩,hu,hv⟩ := (he w U V).mp hm
  exact ⟨w,U,V,ha,hb,hu,hv,fun b A hA B hB h₀ h₁ => hmx (b,A,B)
    ((he b A B).mpr ⟨⟨hA,hB⟩,h₀,h₁⟩)⟩

theorem select (f : X → Y → Bool) (z : Matrix X I ℝ) (v : Matrix Y J ℝ)
    (t L s : ℝ) (hs : S.Nonempty) (ht : T.Nonempty) :
    ∃ w U V, U ⊆ S ∧ V ⊆ T ∧ U.Nonempty ∧ V.Nonempty ∧ Best f z v t L s w U V ∧
      score f z v t L s w S T ≤ score f z v t L s w U V := by
  obtain ⟨w,U,V,ha,hb,hu,hv,hm⟩ := select_any (score f z v t L s) hs ht
  exact ⟨w,U,V,ha,hb,hu,hv,fun b P hp Q hq hn hj => hm b P (hp.trans ha) Q
    (hq.trans hb) hn hj,hm w S Subset.rfl T Subset.rfl hs ht⟩

theorem Best.swap (h : Best f z v t L s w S T) :
    Best (Function.swap f) v z t L s w T S := by
  intro b U hu V hv hn hj
  simpa only [score,reverse,add_comm] using h b V hv U hu hj hn

theorem Best.minority (h : Best f z v t L s w S T) (hs : 0 < s) (hL : 0 < L)
    (hu : S.Nonempty) (hv : T.Nonempty) : rate f w S T ≤ 1/2 := by
  have hc := h (!w) _ Subset.rfl _ Subset.rfl hu hv
  unfold score at hc
  have he : log (rate f w S T+s) ≤ log (rate f (!w) S T+s) := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [hc]
  have hn (b : Bool) := add_pos_of_nonneg_of_pos (rate_nn f b S T) hs
  have hx := (log_le_log_iff (hn _) (hn _)).mp he
  linarith only [hx,both f w hu hv]

end LogRank.JointPick
