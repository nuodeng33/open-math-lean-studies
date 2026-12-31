import GridSymmetry

/-! All relations are imposed in every possible monomial translate.
A relation of degree at most d can first be multiplied to degree d.
The remaining relations may have degree d+s with fixed s. -/
namespace SparseHiggs
open Finset
variable {ι κ ρ C : Type*} [Fintype ι]

abbrev Values (ι κ C : Type*) := κ → (ι → ℕ) → C

structure Rows (ι κ ρ C : Type*) [Fintype ι] (c : κ → ℕ) (d : ℕ) where
  len : ρ → ℕ
  tag : (r : ρ) → Fin (len r) → κ
  shift : (r : ρ) → Fin (len r) → ι → ℕ
  s : ρ → ℕ
  deg : ∀ r j, wt (shift r j) + c (tag r j) = d + s r
  test : (r : ρ) → (Fin (len r) → C) → Prop

def Sat {c : κ → ℕ} {d : ℕ} (R : Rows ι κ ρ C c d) (t : ℕ)
    (g : Values ι κ C) : Prop :=
  ∀ r v, wt v + R.s r = t →
    R.test r (fun j ↦ g (R.tag r j) (fun i ↦ R.shift r j i + v i))

def Valid [Zero C] (c : κ → ℕ) (t : ℕ) (g : Values ι κ C) : Prop :=
  ∀ k v, wt v + c k ≠ t → g k v = 0

def Follows (a q p : ℕ) (c : κ → ℕ) (f : (ι → ℕ) → Values ι κ C)
    (g : Values ι κ C) : Prop :=
  ∀ u k v, wt u = q → wt v + c k = p*q*a →
    g k (fun i ↦ packet a u i + v i) = f u k v

theorem wtAdd (x y : ι → ℕ) : wt (fun i ↦ x i + y i) = wt x + wt y :=
  Finset.sum_add_distrib

variable [DecidableEq ι]
variable {a q n p : ℕ} {c : κ → ℕ}
  {f : (ι → ℕ) → Values ι κ C} {g : Values ι κ C}

theorem rowDescent {R : Rows ι κ ρ C c (q*a)} (hs : ∀ r, R.s r < a)
    (h : Fintype.card ι < (n-1)*q) (hn : 1 ≤ n) (hp : n ≤ p)
    (hf : ∀ u, wt u = q → Sat R ((p-1)*q*a) (f u))
    (hg : Follows a q p c f g) : Sat R (p*q*a) g := by
  intro r v hv
  obtain ⟨u,w,hu,hw,he⟩ := divide h hn hp (hs r) v hv
  have hw' (j : Fin (R.len r)) :
      wt (fun i ↦ R.shift r j i + w i) + c (R.tag r j) = p*q*a := by
    have h1 := R.deg r j
    have h2 := congrArg (fun z : ℕ ↦ z*q*a)
      (Nat.sub_add_cancel (show 1 ≤ p by omega))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h2
    rw [wtAdd]
    omega
  have hval (j : Fin (R.len r)) :
      g (R.tag r j) (fun i ↦ R.shift r j i + v i) =
      f u (R.tag r j) (fun i ↦ R.shift r j i + w i) := by
    rw [← hg u _ _ hu (hw' j)]
    congr 1
    funext i
    rw [he i]
    omega
  rw [funext hval]
  exact hf u hu r w hw

variable [Zero C]

theorem uniqueness {g' : Values ι κ C}
    (hc : ∀ k, c k < a) (h : Fintype.card ι < (n-1)*q)
    (hn : 1 ≤ n) (hp : n ≤ p)
    (hg : Valid c ((p+1)*q*a) g) (hg' : Valid c ((p+1)*q*a) g')
    (hm : Follows a q p c f g) (hm' : Follows a q p c f g') :
    g = g' := by
  funext k v
  by_cases hd : wt v + c k = (p+1)*q*a
  · obtain ⟨u,w,hu,hw,he⟩ := divide h hn (show n ≤ p+1 by omega) (hc k) v hd
    have hw' : wt w + c k = p*q*a := by simpa using hw
    rw [funext he,hm _ _ _ hu hw',hm' _ _ _ hu hw']
  · rw [hg k v hd,hg' k v hd]

end SparseHiggs
