module

public import LogRank.TraceCapMask

/-! Only columns below the weight cutoff need to come from genuine moments. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.TraceCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {j d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

theorem active_snapshot (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ}
    (hv : v ∈ broad w (2*W) z x) (b : Key Z j) (hb : wt w b ≤ W) :
    (snapshot hd v).col (embed Z h b) ∈ pos w W z x := by
  obtain ⟨u,hu,he⟩ := hv
  have hp : F z x * snapshot hd u = snapshot hd u :=
    snapshot_preserved hd hd' (fun i => z i-z x) hu (clean_fixed z x)
  have hs := (mem_positive z x).mp (F_identity hp (embed Z h b))
  refine ⟨⟨_,hs.1,?_⟩,?_⟩
  · intro a ha
    let A := embed Z hd a
    let B := embed Z hd (embed Z h b)
    have hl : A.val.length + B.val.length ≤ D :=
      (Nat.add_le_add a.property (b.property.trans h)).trans hd'
    have hc : wt w (Jet.append A B hl) ≤ 2*W := by
      unfold wt
      rw [Jet.append,List.map_append,List.sum_append]
      change wt w a + wt w b ≤ 2*W
      omega
    change hankel v A B = hankel u A B
    simp only [hankel,of_apply]
    have hq (t : Key Z D → ℝ) :
        ((merge Z D)ᵀ *ᵥ t) (A,B) = t (Jet.append A B hl) := merge_read A B hl t
    rw [hq,hq,he _ hc]
  · change hankel v (empty Z D) (embed Z hd (embed Z h b)) = 0
    exact hankel_empty _ _

def screen (w : Z → ℕ) (W j : ℕ) : Op Z j :=
  diagonal fun a => if wt w a ≤ W then 1 else 0

theorem screened {I : Type} (M : Matrix I (Key Z j) ℝ) (a : I) (b : Key Z j) :
    (M * screen w W j) a b = if wt w b ≤ W then M a b else 0 := by
  rw [screen,mul_diagonal]
  split <;> simp

theorem screen_short : Moment.Contractive (screen w W j) := by
  intro u
  change en _ ≤ en _
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  rw [screen,mulVec_diagonal]
  split
  · rw [one_mul]
  rw [zero_mul,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem keeps (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (hv : v ∈ broad w (2*W) z x) :
    F₀ w W z x * snapshot hd v * keyPad Z h * screen w W j =
      snapshot hd v * keyPad Z h * screen w W j := by
  ext a b
  rw [screened,screened]
  split
  · next hb =>
    rw [keyPad_right,keyPad_right]
    exact congrFun (F₀_fix _ _ _ _ (active_snapshot h hd hd' z x hv b hb)) a
  rfl

end LogRank.Grade.TraceCap
