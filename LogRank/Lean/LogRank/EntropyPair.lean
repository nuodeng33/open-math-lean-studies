module

public import LogRank.RelativeStep

/-! A signed product can be represented using two positive terms
and free offsets. The quadratic charge is approached from above. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

variable {d : ℝ}

theorem centered_fee (hp : Law p) (hq : Law q) (h : ∀ i, 0 < p i) (k : ∀ j, 0 < q j)
    (hu : ∑ i, p i * u i = 0) (hv : ∑ j, q j * v j = 0) (hd : 0 < d) :
    Pays p q (pair u v) ((1+d)/2 * (second p u + second q v)) := by
  obtain ⟨t,ht,e,g⟩ := tiny_both u v hd
  let c := 1/(2*t^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ := Pays.term (p := p) (q := q) (e.law hp h hd.le hu) (g.law hq k hd.le hv) hc
  have h₂ := Pays.term (p := p) (q := q)
    (e.neg.law hp h hd.le hu) (g.neg.law hq k hd.le hv) hc
  have hh := (h₁.add h₂).add (Pays.offset (p := p) (q := q)
    (fun _ => -2*c) (fun _ => 0))
  have hs : c • atom p q (perturb p u t) (perturb q v t) +
      c • atom p q (perturb p u (-t)) (perturb q v (-t)) +
      (fun (_ : X) (_ : Y) => -2*c+0) = pair u v := by
    funext i j
    simp only [atom,perturb,pair,Pi.div_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,c]
    field_simp [(h i).ne',(k j).ne']
    ring
  rw [hs] at hh
  apply hh.mono
  have he := mul_le_mul_of_nonneg_left (add_le_add (e.entropy h hd.le)
    (g.entropy k hd.le)) hc
  have hm : c * (t^2*(1+d)*second p u + t^2*(1+d)*second q v) =
      (1+d)/2 * (second p u + second q v) := by unfold c; field_simp
  rw [hm] at he
  linarith only [he]

theorem product_fee (hp : Law p) (hq : Law q) (h : ∀ i, 0 < p i) (k : ∀ j, 0 < q j)
    (u : X → ℝ) (v : Y → ℝ) (hd : 0 < d) :
    Pays p q (pair u v) ((1+d)/2 * (second p u + second q v)) := by
  let a := avg (fun i => p i * u i)
  let c := avg (fun j => q j * v j)
  obtain ⟨hu,he⟩ := second_shift hp u
  obtain ⟨hv,hg⟩ := second_shift hq v
  have ht := (centered_fee hp hq h k hu hv hd).add
    (Pays.offset (fun i => u i*c) (fun j => a*v j-a*c))
  have hs : pair (fun i => u i-a) (fun j => v j-c) +
      (fun i j => u i*c + (a*v j-a*c)) = pair u v := by
    funext i j
    simp only [pair,Pi.add_apply]
    ring
  have hm := ht.mono (d := (1+d)/2 * (second p u + second q v)) (by
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (add_le_add he hg) (by positivity))
  rw [← hs]
  exact hm

end LogRank.Signal
