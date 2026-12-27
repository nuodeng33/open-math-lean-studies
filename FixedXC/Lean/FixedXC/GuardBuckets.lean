module

public import FixedXC.BufferedBands

/-! Use a whole bucket as the interior of each band. Rapid separation is
assumed only along transversals, one independently chosen row per slot. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

variable {t n m k r : ℕ} {K : ℝ}

def restrictBands (B : Bands n m 1) (b : Fin t ↪o Fin m) : Bands n t 1 where
  left i := B.left (b i)
  right i := B.right (b i)
  atRow i := B.atRow (b i)
  unique i := B.unique (b i)
  before i := B.before (b i)
  after i := B.after (b i)
  apart _ _ h := B.apart _ _ (b.strictMono h)
  span i := B.span (b i)

theorem middle_injective (B : Bands n t 1) :
    Function.Injective (fun i => B.atRow i 0) := by
  intro i j h
  have he : (i,(0 : Fin 1)) = (j,0) := B.inj h
  exact congrArg Prod.fst he

/-- Freeze all guard slots. Vary only the one interior slot needed for
each comparison, preserving the rapidity of the chosen transversal. -/
theorem transversal_guarded {X : Type} (hK : 1 < K) (x₀ : X)
    (A : Fin n → X → Row k) (h : ∀ z : Fin n → X, Rapid (K*K) (fun i => A i (z i)))
    (B : Bands n t 1)
    (hb : ∀ p q : Fin k, p < q →
      Buffered K (fun i => A (B.left i) x₀ q / A (B.left i) x₀ p)
        (fun i => A (B.right i) x₀ q / A (B.right i) x₀ p)) :
    Guarded (fun i => A (B.left i) x₀) (fun i => A (B.right i) x₀)
      (fun i x => A (B.atRow i 0) x) K := by
  let F i := A i x₀
  have hf : Rapid (K*K) F := h (fun _ => x₀)
  let G i x j := A j (if j = B.atRow i 0 then x else x₀)
  have hg (i x) : Rapid (K*K) (G i x) := h (fun j => if j = B.atRow i 0 then x else x₀)
  have he (i x) : G i x (B.atRow i 0) = A (B.atRow i 0) x := by simp [G]
  have left (i x) : G i x (B.left i) = A (B.left i) x₀ := by
    simp [G,(B.before i 0).ne]
  have right (i x) : G i x (B.right i) = A (B.right i) x₀ := by
    simp [G,(B.after i 0).ne']
  have kp := zero_lt_one.trans hK
  refine ⟨fun _ _ => hf.1 _ _,fun _ _ => hf.1 _ _,fun i x a => ?_,fun i x => ?_,
    ⟨n,B,F,hf,fun _ => rfl,fun _ => rfl⟩,fun p q hpq i x => ?_,fun p q hpq i x => ?_,hb⟩
  · rw [← he]
    exact (hg i x).1 _ a
  · rw [← left i x, ← right i x, ← he i x]
    exact (hg i x).between (mul_pos kp kp) (B.before i 0) (B.after i 0)
  · rw [← left i x, ← he i x]
    exact (hg i x).ratio_mono hK hpq (B.before i 0)
  · rw [← right i x, ← he i x]
    exact (hg i x).ratio_mono hK hpq (B.after i 0)

def slots (r t : ℕ) := bandCount r t * (1+2)

theorem buffered_buckets {X : Type} (t : ℕ) (hk : k ≤ r) (hK : 1 < K) (x₀ : X)
    (A : Fin (slots r t) → X → Row k)
    (h : ∀ z : Fin (slots r t) → X, Rapid (K*K) (fun i => A i (z i))) :
    ∃ J : Fin t ↪ Fin (slots r t), ∃ U V : Fin t → Row k,
      Guarded U V (fun i x => A (J i) x) K := by
  let F i := A i x₀
  have hf : Rapid (K*K) F := h (fun _ => x₀)
  let B := Bands.consecutive (bandCount r t) 1
  obtain ⟨b,hb⟩ := select_buffered t hk hK (fun i => F (B.left i))
    (fun i => F (B.right i)) (fun _ _ => hf.1 _ _) (fun _ _ => hf.1 _ _)
    (fun _ _ hpq _ _ hij => hf.ratio hpq (B.apart _ _ hij))
  let C := restrictBands B b
  exact ⟨⟨_,middle_injective C⟩,_,_,transversal_guarded hK x₀ A h C hb⟩

end FixedXC.Power
