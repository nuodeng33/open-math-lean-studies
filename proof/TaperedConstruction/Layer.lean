module

public import TaperedConstruction.Columns

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

def source (V : Space ℝ) (n b : ℕ) (τ : ℝ) (Y : ℕ → ℝ[X]) : Space ℝ :=
  V ⊔ Submodule.span ℝ (Set.range fun j : Fin b => sourceValue n b τ Y j.val)

def times (p : ℝ[X]) (V : Space ℝ) : Space ℝ :=
  V.map (LinearMap.mulLeft ℝ p)

def lower (V : Space ℝ) (n b : ℕ) (τ : ℝ) (Y : ℕ → ℝ[X]) (i : ℕ) : Space ℝ :=
  (source V n b τ Y ⊔ Submodule.span ℝ {diagonal n b}) ⊔ times (D n b (mark τ i)) V

def side (V Z : Space ℝ) (n b : ℕ) (τ : ℝ) (Y : ℕ → ℝ[X]) (i : ℕ) : Space ℝ :=
  lower V n b τ Y i ⊔ times (X^(e n b)) Z

variable {V W Z : Space ℝ} {n b i L : ℕ} {τ : ℝ} {Y : ℕ → ℝ[X]}

lemma times_mem {p q : ℝ[X]} (h : q ∈ V) : p*q ∈ times p V :=
  ⟨q,h,rfl⟩

lemma source_mem {j : ℕ} (hj : j < b) :
    sourceValue n b τ Y j ∈ source V n b τ Y :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)

theorem source_prefix (h : Prefix V n) (hτ : 0 < τ) :
    Prefix (source V n b τ Y) (n+b) :=
  h.extend le_sup_left (fun _ hj => ⟨_,source_mem hj,next_starts Y hτ hj⟩)

theorem lower_prefix (h : Prefix V n) (hx : ∀ j < b, X^j ∈ V)
    (hτ : 0 < τ) (hu : Upper V n b (mark τ i)) :
    Prefix (lower V n b τ Y i) (e n b) := by
  intro f
  obtain ⟨p,hp,ph⟩ := h f
  let z := D n b (mark τ i)
  obtain ⟨q,hq,qh⟩ := hu (fun k => f (n+b+k) - p.coeff (n+b+k))
  let W := lower V n b τ Y i
  have hW (j : ℕ) (hj : j < b) : sourceValue n b τ Y j ∈ W :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (source_mem hj))
  have hx' (j : ℕ) (hj : j < b) : z * X^j ∈ W :=
    Submodule.mem_sup_right (times_mem (hx j hj))
  have hc : diagonal n b ∈ W :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨g,hg,gh⟩ := middle_block hτ hW hx' hc
    (fun k => f k - p.coeff k - (z*q).coeff k)
  have hp' : p ∈ W :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hp))
  refine ⟨p + z*q + g, W.add_mem (W.add_mem hp' (Submodule.mem_sup_right (times_mem hq))) hg,
    fun k hk => ?_⟩
  rw [coeff_add,coeff_add,gh k hk]
  rcases lt_or_ge k n with h₁|h₁
  · rw [ite_eq_right (fun hl => h₁.not_ge hl.1),ph k h₁,D_coeff_low b _ q h₁]
    ring
  rcases lt_or_ge k (n+b) with h₂|h₂
  · rw [ite_eq_left ⟨h₁,h₂⟩]
    ring
  rw [ite_eq_right (fun hl => h₂.not_gt hl.2),add_zero]
  have hk' : k-n-b < n := by unfold e at hk; omega
  have he : n+b+(k-n-b) = k := by omega
  have hq' := qh _ hk'
  rw [he] at hq'
  have hfinal : (z*q).coeff k = f k - p.coeff k := by
    conv_lhs => rw [←he]
    rw [D_coeff_upper]
    exact hq'
  rw [hfinal]
  ring

theorem side_prefix (h : Prefix V n) (hz : Prefix Z L) (hx : ∀ j < b, X^j ∈ V)
    (hτ : 0 < τ) (hu : Upper V n b (mark τ i)) :
    Prefix (side V Z n b τ Y i) (L+e n b) := by
  rw [add_comm]
  have hl : Prefix (lower V n b τ Y i) (e n b) := lower_prefix h hx hτ hu
  apply hl.extend le_sup_left
  intro j hj
  obtain ⟨p,hp,hq⟩ := hz.starts hj
  exact ⟨_,Submodule.mem_sup_right (times_mem hp),hq.shift _⟩

theorem side_parts {p : ℝ[X]} (hp : p ∈ side V Z n b τ Y i) :
    ∃ f ∈ source V n b τ Y ⊔ Submodule.span ℝ {diagonal n b},
      ∃ g ∈ V, ∃ w ∈ Z, p = X^(e n b)*w + D n b (mark τ i)*g + f := by
  obtain ⟨a,ha,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨f,hf,_,⟨g,hg,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ha
  refine ⟨f,hf,g,hg,w,hw,?_⟩
  change f + D n b (mark τ i) * g + X ^ e n b * w = _
  ring

end
end MultiplicationBudget.TaperedConstruction
