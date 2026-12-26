module

public import ReflectionB.Ultra

/-! Each rational polynomial commutes with reduction along an ultrafilter, as does the full raw map. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

namespace Ultra
variable {ι : Type} (u : Ultrafilter ι) {m : ℕ}

def pack (y : ι → Fin m → ℂ) : Fin m → FieldAt u :=
  fun j => q u (fun i => y i j)

lemma pack_surjective (x : Fin m → FieldAt u) : ∃ y, pack u y = x := by
  choose f hf using fun j => lift u (x j)
  exact ⟨fun i j => f j i,funext hf⟩

lemma pack_eq {x y : ι → Fin m → ℂ} :
    pack u x = pack u y ↔ ∀ᶠ i in u, x i = y i := by
  constructor
  · intro e
    have h : ∀ᶠ i in u, ∀ j, x i j = y i j :=
      eventually_all.mpr fun j => (eq_iff u).mp (congrFun e j)
    exact h.mono fun _ h => funext h
  intro h
  exact funext fun j => (eq_iff u).mpr (h.mono fun _ he => congrFun he j)

lemma pack_ne {x y : ι → Fin m → ℂ} :
    pack u x ≠ pack u y ↔ ∀ᶠ i in u, x i ≠ y i :=
  (not_congr (pack_eq u)).trans Ultrafilter.eventually_not.symm

lemma natural_eval {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (v : Fin m → R) (p : MP m) :
    f (aeval v p) = aeval (f ∘ v) p := by
  rw [aeval_def,aeval_def,hom_eval₂]
  rw [Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)]
  rfl

def bundle (y : ι → Fin m → ℂ) (j : Fin m) (i : ι) : ℂ := y i j

lemma pack_eval (y : ι → Fin m → ℂ) (p : MP m) :
    aeval (pack u y) p = q u (fun i => aeval (y i) p) := by
  change aeval (q u ∘ bundle y) p = _
  rw [← natural_eval]
  apply congrArg (q u)
  ext i : 1
  exact natural_eval (Pi.evalRingHom _ i) (bundle y) p

lemma pack_outputs (w : ι → Slots ℂ) :
    vec (raw (pack u w)) = pack u (fun i => vec (raw (w i))) := by
  change vec (raw (q u ∘ bundle w)) = _
  rw [← map_vec]
  ext j : 1
  apply congrArg (q u)
  ext i : 1
  exact congrFun (map_vec (Pi.evalRingHom _ i) (bundle w)) j

end Ultra

end
end MultiplicationBudget.ReflectionB
