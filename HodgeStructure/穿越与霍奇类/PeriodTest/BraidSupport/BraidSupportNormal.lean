import BraidSupportFull
import Mathlib.Tactic.NoncommRing

namespace BraidSupport

variable {V Z : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def rankOne (v : V) (f : Module.Dual ℚ V) : Module.End ℚ V := f.smulRight v

theorem unipotent {v : V} {f : Module.Dual ℚ V} (h : f v = 0) :
    (1+rankOne v f)*(1-rankOne v f) = 1 ∧ (1-rankOne v f)*(1+rankOne v f) = 1 := by
  have hs : rankOne v f * rankOne v f = 0 := by
    ext x
    rw [mul_apply_eq_comp]
    change f (f x • v) • v = 0
    rw [map_smul, h, smul_zero, zero_smul]
  constructor <;> noncomm_ring [hs]

def By (N T : Module.End ℚ V) := (1+N)*T*(1-N)

theorem differential {H : Submodule ℚ (Module.End ℚ V)}
    {N T : Module.End ℚ V} (hp : By N T ∈ H) (hm : By (-N) T ∈ H) :
    N*T - T*N ∈ H := by
  have hd := H.sub_mem hp hm
  have he : By N T - By (-N) T = (2 : ℚ) • (N*T - T*N) := by
    rw [two_smul]
    unfold By
    noncomm_ring
  rw [he, H.smul_mem_iff (show (2 : ℚ) ≠ 0 by decide)] at hd
  exact hd

theorem direction_eq {Q : Pairing V} {v : V} {f : Module.Dual ℚ V}
    {c : ℚ} (h : ∀ x, Q.form v x = c * f x) :
    E Q v = c • rankOne v f := by
  ext x
  rw [E_val, h, mul_smul]
  rfl

theorem normal [Module.Finite ℚ V] [Nontrivial Z]
    (Q : Pairing V) (v : Z → V) (f : Z → Module.Dual ℚ V)
    (hgraph : Joined (fun i j => f j (v i)))
    (hk : ∀ x, (∀ i, f i x = 0) → x = 0)
    (hpres : ∀ i x y, Q.form (x + f i x • v i) (y + f i y • v i) = Q.form x y)
    (H : Submodule ℚ (Module.End ℚ V))
    (hconj : ∀ i T, T ∈ H →
      By (rankOne (v i) (f i)) T ∈ H ∧ By (-rankOne (v i) (f i)) T ∈ H)
    (i : Z) (hi : rankOne (v i) (f i) ∈ H)
    {T : Module.End ℚ V} (hT : Symplectic Q T) : T ∈ H := by
  have he (j : Z) : ∃ c : ℚ, c ≠ 0 ∧ ∀ x, Q.form (v j) x = c * f j x := by
    obtain ⟨k,hk'⟩ := neighbor hgraph j
    obtain ⟨l,hl⟩ := incoming hgraph j
    have hv : v j ≠ 0 := fun e => hk' (by rw [e, map_zero])
    exact scaled Q (v j) (f j) (hpres j) hv ⟨v l,hl⟩
  have hs : Stable Q v H := by
    intro j A hA
    obtain ⟨c,_,hc⟩ := he j
    obtain ⟨hp,hm⟩ := hconj j A hA
    rw [direction_eq hc, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact H.smul_mem c (differential hp hm)
  have hj : Joined (fun i j => Q.form (v j) (v i)) := by
    intro a b
    refine Relation.ReflTransGen.mono (r := edge (fun i j => f j (v i))) ?_ a b (hgraph a b)
    intro k l h
    obtain ⟨c,hc,hl⟩ := he l
    refine ⟨h.1, ?_⟩
    change Q.form (v l) (v k) ≠ 0
    rw [hl]
    exact mul_ne_zero hc h.2
  obtain ⟨c,_,hc⟩ := he i
  exact full hs hj (span_directions Q v f he hk) i
    (by rw [direction_eq hc]; exact H.smul_mem _ hi) hT

end BraidSupport
