import GridCapacity

/-! Dual Koszul exactness on all monomials of a shifted polynomial ring.
No vector-space structure on the coefficient codomain is required. -/
namespace SparseHiggs
open Finset
variable {ι C : Type*} [Fintype ι]
variable {a c q n p : ℕ}

def Exchange (a c q p : ℕ) (f : (ι → ℕ) → (ι → ℕ) → C) : Prop :=
  ∀ u v w, wt u = q → wt v = q → wt w + c = (p-1)*q*a →
    f u (fun i ↦ packet a v i + w i) = f v (fun i ↦ packet a u i + w i)

def rem (a : ℕ) (x u : ι → ℕ) (i : ι) : ℕ := x i - packet a u i

theorem edge {x u v : ι → ℕ} {f : (ι → ℕ) → (ι → ℕ) → C}
    (hn : 1 ≤ p) (hc : c < a) (hd : wt x + c = (p+1)*q*a)
    (he : Exchange a c q p f) (hu : Fit (cap x a) q u) (hv : Fit (cap x a) q v)
    (h : ∀ i, u i + v i ≤ cap x a i) : f u (rem a x u) = f v (rem a x v) := by
  let w := fun i ↦ x i - (packet a u i + packet a v i)
  have lex (i : ι) : packet a u i + packet a v i ≤ x i := by
    unfold packet
    rw [← Nat.add_mul]
    exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hc)).mp (h i)
  have hw : wt w + c = (p-1)*q*a := by
    have t : wt w + wt (fun i ↦ packet a u i + packet a v i) = wt x := residual lex
    have s : wt (fun i ↦ packet a u i + packet a v i) =
        wt (packet a u) + wt (packet a v) := Finset.sum_add_distrib
    rw [s, packetWt, packetWt, hu.1, hv.1] at t
    have prod := congrArg (fun z : ℕ ↦ z*q*a) (Nat.sub_add_cancel hn)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at prod
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hd
    omega
  have ru : rem a x u = fun i ↦ packet a v i + w i := by
    funext i
    have h' := lex i
    unfold rem w
    omega
  have rv : rem a x v = fun i ↦ packet a u i + w i := by
    funext i
    have h' := lex i
    unfold rem w
    omega
  rw [ru,rv]
  exact he u v w hu.1 hv.1 hw

variable [DecidableEq ι]

theorem extendAt {x : ι → ℕ} {f : (ι → ℕ) → (ι → ℕ) → C}
    (h : Fintype.card ι < (n-1)*q) (hn : 1 ≤ n) (hp : n ≤ p)
    (hc : c < a) (hd : wt x + c = (p+1)*q*a) (he : Exchange a c q p f) :
    ∃! z, ∀ u, Fit (cap x a) q u → z = f u (rem a x u) := by
  have bound := slack hc hd (surplus h hn hp).2
  refine dualExact bound _ ?_
  exact fun u v hu hv e ↦ edge (le_trans hn hp) hc hd he hu hv e

def OnDegree (ι : Type*) [Fintype ι] (c t : ℕ) :=
  {x : ι → ℕ // wt x + c = t}

theorem extendGrid {f : (ι → ℕ) → (ι → ℕ) → C}
    (h : Fintype.card ι < (n-1)*q) (hn : 1 ≤ n) (hp : n ≤ p)
    (hc : c < a) (he : Exchange a c q p f) :
    ∃! g : OnDegree ι c ((p+1)*q*a) → C,
      ∀ x u, Fit (cap x.val a) q u → g x = f u (rem a x.val u) := by
  let H := fun x : OnDegree ι c ((p+1)*q*a) ↦ extendAt h hn hp hc x.property he
  let g := fun x ↦ Classical.choose (H x).exists
  have hg := fun x ↦ Classical.choose_spec (H x).exists
  refine ⟨g,hg,fun other ho ↦ ?_⟩
  funext x
  exact (H x).unique (ho x) (hg x)

end SparseHiggs
