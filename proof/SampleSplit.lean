module
public import ShellDepth
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
variable {m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
/-- Samples selected by the prospective certificate are fixed first; its allowed set
for each remaining independent sample may depend arbitrarily on those selected samples. -/
def splitEvent (I : Finset (Fin m)) (G : (I → Ω) → Finset Ω) : Finset (Fin m → Ω) :=
  univ.filter fun x => ∀j : {j : Fin m // j ∉ I}, x j ∈ G (fun i => x i)

theorem splitEvent_count (I : Finset (Fin m)) (G : (I → Ω) → Finset Ω) :
    (splitEvent I G).card ≤ ∑ t : I→Ω, (G t).card ^ (m-I.card) := by
  classical
  let V := (t : I → Ω) × ({j : Fin m // j ∉ I} → (G t))
  let f (x : splitEvent I G) : V :=
     ⟨fun i => x.val i, fun j => ⟨x.val j, ((mem_filter.mp x.property).2 j)⟩⟩
  have h : Function.Injective f := by
    intro x y he
    apply Subtype.ext; funext j
    by_cases hj : j∈I
    · exact congrArg (fun z : V => z.1 ⟨j,hj⟩) he
    · exact congrArg (fun z : V => (z.2 ⟨j,hj⟩).val) he
  have hc := Fintype.card_le_of_injective f h
  simpa only [V,Fintype.card_coe,Fintype.card_sigma,Fintype.card_fun,Fintype.card_subtype_compl,
    Fintype.card_fin] using hc

theorem splitEvent_probability (I : Finset (Fin m)) (G : (I → Ω) → Finset Ω)
    (b : ℝ) (_hb : 0≤b) (hΩ : 0 < Fintype.card Ω)
    (hG : ∀ t, ((G t).card:ℝ) ≤ b * Fintype.card Ω) :
    ((splitEvent I G).card:ℝ)/(Fintype.card Ω)^m ≤ b^(m-I.card) := by
  let n:=Fintype.card Ω
  have hn : (0:ℝ)<n := by exact_mod_cast hΩ
  have hI : I.card ≤m := by simpa using I.card_le_univ
  have hh := splitEvent_count I G
  have h : ((splitEvent I G).card:ℝ) ≤ ∑t:I→Ω, ((G t).card:ℝ)^(m-I.card) := by exact_mod_cast hh
  apply (div_le_iff₀ (pow_pos hn m)).mpr
  calc
    _ ≤ _ := h
    _ ≤ ∑_t:I→Ω, (b*n)^(m-I.card) :=
      sum_le_sum fun t _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hG t) _
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,
        mul_pow]
      change (n:ℝ)^I.card * (b^(m-I.card)*n^(m-I.card)) = b^(m-I.card)*n^m
      conv_rhs => enter [2,2]; rw [← Nat.add_sub_of_le hI]
      rw [pow_add]
      ring
end StructureCompetition.Angular.WeightedCube
