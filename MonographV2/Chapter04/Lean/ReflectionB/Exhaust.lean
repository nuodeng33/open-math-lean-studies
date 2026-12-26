module

public import ReflectionB.Pack

/-! Returning all ordered points of a finite fiber from the ultraproduct. The image contains no omitted points. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

namespace Ultra
variable {ι : Type} (u : Ultrafilter ι) {y : ι → Slots ℂ}

theorem exhaust (v : Fiber (pack u y) → ι → Slots ℂ)
    (hv : ∀ j, pack u (v j) = j.val) :
    ∀ᶠ i in u, ∀ w : Slots ℂ, vec (raw w) = y i → ∃ j, v j i = w := by
  by_contra hh
  have hx := Ultrafilter.eventually_not.mpr hh
  have hw : ∀ᶠ i in u, ∃ w : Slots ℂ, vec (raw w) = y i ∧ ∀ j, v j i ≠ w := by
    filter_upwards [hx] with i hi
    push Not at hi
    exact hi
  let A := fun i w => vec (raw w) = y i ∧ ∀ j, v j i ≠ w
  have chooseW (i) (h : ∃ w, A i w) : ∃ w, A i w := h
  choose! W hW using chooseW
  have he := hw.mono (fun i hi => hW i hi)
  have hi : vec (raw (pack u W)) = pack u y := by
    rw [pack_outputs]
    exact (pack_eq u).mpr (he.mono fun i h => h.1)
  let j : Fiber (pack u y) := ⟨pack u W,hi⟩
  exact (pack_ne u (x := v j) (y := W)).mpr (he.mono fun i h => h.2 j) (hv j)

theorem transferred (h : AlgebraicIndependent ℚ (pack u y)) :
    ∀ᶠ i in u, Finite (Fiber (y i)) ∧ Nat.card (Fiber (y i)) = N := by
  obtain ⟨hf,card⟩ := geometric h
  let P := Fiber (pack u y)
  choose v hv using fun j : P => pack_surjective u j.val
  have hit : ∀ᶠ i in u, ∀ j, vec (raw (v j i)) = y i := by
    apply eventually_all.mpr
    intro j
    apply (pack_eq u).mp
    rw [← pack_outputs,hv]
    exact j.property
  have unique : ∀ᶠ i in u, ∀ j k : P, v j i = v k i → j = k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases he : j = k
    · exact Eventually.of_forall fun _ _ => he
    have hn : pack u (v j) ≠ pack u (v k) := by
      rw [hv,hv]
      exact fun e => he (Subtype.ext e)
    exact ((pack_ne u).mp hn).mono (fun _ hn e => False.elim (hn e))
  filter_upwards [hit,unique,exhaust u v hv] with i hi hu ha
  let f : P → Fiber (y i) := fun j => ⟨v j i,hi j⟩
  have bij : Function.Bijective f := by
    refine ⟨fun j k e => hu j k (congrArg Subtype.val e),?_⟩
    rintro ⟨w,hw⟩
    obtain ⟨j,hj⟩ := ha w hw
    exact ⟨j,Subtype.ext hj⟩
  let e := Equiv.ofBijective f bij
  exact ⟨Finite.of_equiv P e,(Nat.card_congr e.symm).trans card⟩

end Ultra

end
end MultiplicationBudget.ReflectionB
