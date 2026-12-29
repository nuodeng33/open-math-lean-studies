import ShellCore

namespace RootShell
open Finset

def cost (L : List Link) (x : V → ℤ) := ∑ i, net L i * x i
def closed (L : List Link) (x : V → ℤ) := ∀ e ∈ L, x e.s ≤ x e.t

theorem netCons (e : Link) (L : List Link) (i : V) :
    net (e::L) i = incident e i + net L i := by simp [net]

theorem singleCharge (e : Link) (x : V → ℤ) :
    ∑ i, incident e i * x i = e.f * (x e.s - x e.t) := by
  simp only [incident,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,mul_sub]

theorem decompose (e : Link) (L : List Link) (x : V → ℤ) :
    cost (e::L) x = e.f * (x e.s - x e.t) + cost L x := by
  simp only [cost,netCons,add_mul,sum_add_distrib,singleCharge]

theorem weak (L : List Link) (x : V → ℤ) (hp : positive L) (hc : closed L x) :
    cost L x ≤ 0 ∧ (cost L x = 0 → ∀ e ∈ L, x e.s = x e.t) := by
  induction L with
  | nil => simp [cost,net]
  | cons e t ih =>
    have hf := hp e (List.mem_cons_self ..)
    have hs := hc e (List.mem_cons_self ..)
    have hi := ih (fun a h => hp a (List.mem_cons_of_mem _ h))
      (fun a h => hc a (List.mem_cons_of_mem _ h))
    have hpm := mul_nonpos_of_nonneg_of_nonpos hf.le (sub_nonpos.mpr hs)

    rw [decompose]
    refine ⟨add_nonpos hpm hi.1, ?_⟩
    intro h a h'
    rcases List.mem_cons.mp h' with h' | h'
    · subst a
      have he : e.f * (x e.s - x e.t) = 0 := by omega
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hf.ne')
    · exact hi.2 (by omega) a h'

theorem strict (x : V → ℤ) (hc : closed base x) (hn : ∃ i, x i ≠ x 0) :
    cost base x < 0 := by
  obtain ⟨hw,hz⟩ := weak base x valid hc
  obtain ⟨i,hi⟩ := hn
  exact lt_of_le_of_ne hw (fun g => hi (connected x (hz g) i))

theorem forAllCuts (x : V → ℤ)
    (h : ∀ i j, coeff (embed i) (embed j) ≠ 0 → x i ≤ x j) (hn : ∃ i, x i ≠ x 0) :
    (∑ i, (-mass8 i * value3 i) * x i) < 0 := by
  have s := strict x (fun a ha => h _ _ (cover a ha).1) hn
  have t : 2 * cost base x < 0 := mul_neg_of_pos_of_neg (by decide) s
  simpa only [cost, mul_sum, exactNet, ← normalize, mul_assoc] using t

end RootShell
