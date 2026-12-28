module

public import LogRank.WalshMinor

/-! A question tests one real coordinate at one threshold
with an unspecified band on both sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

open Paths
variable {t : ℝ}

open Profile
variable {i : Fin m → Fin r} {u : Fin m → ℝ} {S : Finset X} {D : Finset (Fin m)}

def ask (a : X → Vec r) (i : Fin m → Fin r) (u : Fin m → ℝ) (t : ℝ)
    (x : X) (j : Fin m) (b : Bool) :=
  if b then u j+t ≤ a x (i j) else a x (i j) ≤ u j-t

theorem unambiguous (a : X → Vec r) (i : Fin m → Fin r) (u : Fin m → ℝ) (ht : 0 < t) :
    Consistent (ask a i u t) := by
  intro x j b c h₁ h₂
  cases b <;> cases c <;> simp_all only [ask,Bool.false_eq_true,↓reduceIte] <;> linarith

theorem different (ht : 0 < t) (hs : Shattered (ask a i u t) S D) : Set.InjOn i D := by
  intro j hj l hl he
  by_contra hn
  obtain ⟨x,_,hx⟩ := hs (fun k => decide (k=j))
  obtain ⟨y,_,hy⟩ := hs (fun k => decide (k=l))
  have h₁ := hx j hj
  have h₂ := hx l hl
  have h₃ := hy j hj
  have h₄ := hy l hl
  simp only [ask,decide_eq_true_eq,he,hn,Ne.symm hn,↓reduceIte] at h₁ h₂ h₃ h₄
  linarith

theorem realize_sub (ht : 0 < t) (hs : Shattered (ask a i u t) S D)
    (e : I ↪ ↥D) : ∃ (j : I ↪ Fin r) (v : I → ℝ), Realize a j v t := by
  let l : I ↪ Fin m := e.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hv (k : I) : l k ∈ D := (e k).property
  let j : I ↪ Fin r := ⟨i ∘ l,fun x y h => l.injective (different ht hs (hv x) (hv y) h)⟩
  refine ⟨j,u ∘ l,fun b => ?_⟩
  obtain ⟨x,_,hx⟩ := hs (Function.extend l b (fun _ => false))
  refine ⟨x,fun k => ?_⟩
  have hh := hx (l k) (hv k)
  rw [l.injective.extend_apply] at hh
  exact hh

theorem threshold_size (hb : Bounded a) (hk : 0 < k)
    (hs : Shattered (ask a i u (1/k)) S D) : D.card ≤ 2*k^2 := by
  let n := height (k^2)
  have hp : 2^n ≤ 2*k^2 := by
    rw [show n = Nat.log 2 (k^2) + 1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by positivity))
  by_contra! hn
  have hh : Fintype.card (Bits n) ≤ Fintype.card ↥D := by
    simpa [Bits,Word] using hp.trans hn.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  obtain ⟨j,v,hj⟩ := realize_sub (by positivity) hs e
  have he := exclude hb (by positivity) hj
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_one (by positivity)] at he
  exact (lt_two_height (k^2)).not_ge (by exact_mod_cast he)

theorem threshold_code (hb : Bounded a) (i : Fin m → Fin r) (u : Fin m → ℝ) (hk : 0 < k)
    (S : Finset X) :
    ∃ c : X → Code m (height (m+1)*(2*k^2)+1),
      ∀ x ∈ S, ∀ y ∈ S, c x = c y → Compatible (ask a i u (1/k)) x y :=
  color_vc (unambiguous _ _ _ (by positivity)) (fun _ => threshold_size hb hk)

end LogRank.Charts
