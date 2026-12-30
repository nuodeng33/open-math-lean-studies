import KSFullDeckGlobal

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter

def planeMap (k : Fin 6) (z : V) : KSPatch.D :=
  Atlas.project (KSPatch.glue k (KSPatch.arrange z))

def surface (k : Fin 6) : Set KSPatch.D := {y | (KSPatch.tuple y).meets k}

theorem inject {A : Type} [AddCommGroup A] (k : Fin 6) :
    Function.Injective (KSPatch.split (A:=A) k) :=
  Function.LeftInverse.injective (KSPatch.glueSplit k)

theorem inSlots (z : V) (k : Fin 6) :
    (fun i => input (KSPatch.vector (slots k) i) z) = KSPatch.glue k (KSPatch.arrange z) := by
  let f : Slot →+ Pair := (AddMonoidHom.fst _ _).comp (read 0 z)
  change f ∘ KSPatch.vector (slots k) = _
  apply inject k
  rw [KSPatch.splitGlue,KSPatch.natural k f,KSPatch.split,KSPatch.tupleVec,slots,
    KSLocal.Chart.forwards]
  funext i
  fin_cases i <;> rfl

theorem descends (k : Fin 6) (z : V) :
    KSPatch.split k (planeMap k z) = KSSeed.quotient ∘ KSPatch.arrange z := by
  change KSPatch.split k (KSSeed.quotient ∘ KSPatch.glue k (KSPatch.arrange z)) = _
  rw [KSPatch.natural,KSPatch.splitGlue]

theorem liftable (k : Fin 6) {z : V} (h : plane z) : planeMap k z ∈ surface k := by
  rw [surface,Set.mem_ofPred_eq,KSPatch.onCrossing,descends]
  obtain ⟨a,b,c,d⟩ := h
  change KSSeed.quotient (z 2,z 3) = 0 ∧ KSSeed.quotient (z 0,z 1) = 0
  rw [a,b,c,d]
  exact ⟨map_zero _,map_zero _⟩

def representative (k : Fin 6) (y : KSPatch.D) : V :=
  let s := KSPatch.split k y
  KSPatch.unpack ![0,0,localZ (s 2) (s 2),localZ (s 3) (s 3)]

theorem represents (k : Fin 6) (y : KSPatch.D) (h : y ∈ surface k) :
    plane (representative k y) ∧ planeMap k (representative k y) = y := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_⟩
  obtain ⟨a,b⟩ := (KSPatch.onCrossing k y).mp h
  apply inject k
  rw [descends,representative,KSPatch.packageUnpack]
  funext i
  fin_cases i <;> simp [a,b,canon]

theorem orbit (k : Fin 6) (a : Γ) (z : V) : planeMap k (shift a z) = planeMap k z := by
  apply inject k
  rw [descends,descends]
  funext i
  fin_cases i
  · simp [KSPatch.arrange,shift,offset]
  · simp [KSPatch.arrange,shift,offset]
  · exact projectAdd _ (z 4,z 5)
  exact projectAdd _ (z 6,z 7)

end
end KSDeck