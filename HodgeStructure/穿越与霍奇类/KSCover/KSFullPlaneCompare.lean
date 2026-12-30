import KSFullPlaneNerve

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ V I Sec Data plane downstairs)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable (T : Data A)

def short {p : ℕ} (w : Cell p) : KSDeck.Cell p :=
  ⟨fun i => (w.val i).2,congrArg Prod.snd w.property⟩

def long {p : ℕ} (w : KSDeck.Cell p) : Cell p :=
  ⟨fun i => (0,w.val i),Prod.ext rfl w.property⟩

theorem recover {p : ℕ} (w : KSDeck.Cell p) : short (long w) = w := rfl

theorem shortErase {p : ℕ} (w : Cell (p+1)) (i : ℕ) :
    short (erase w i) = KSDeck.erase (short w) i := rfl

theorem longErase {p : ℕ} (w : KSDeck.Cell (p+1)) (i : ℕ) :
    erase (long w) i = long (KSDeck.erase w i) := by
  apply Subtype.ext
  funext k
  exact Prod.ext (sub_self _) rfl

def inflate (p : ℕ) : (downstairs A).Row p →+ (grid A).Row p where
  toFun x w := x (short w.2)
  map_zero' := rfl
  map_add' _ _ := rfl

def restrict (p : ℕ) : (grid A).Row p →+ (downstairs A).Row p where
  toFun x w := x (0,long w)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inflateFace (p i : ℕ) (x : (downstairs A).Row p) :
    inflate (p+1) (T.nerve.r p i x) = (nerve T).r p i (inflate p x) := rfl

theorem restrictFace (p i : ℕ) (x : (grid A).Row p) :
    restrict (p+1) ((nerve T).r p i x) = T.nerve.r p i (restrict p x) := by
  funext w
  have h : reindex (0,long w) i = (0,long (KSDeck.erase w i)) :=
    Prod.ext (zero_add _) (longErase w i)
  change T.lifted (KSDeck.tag w i) (x (reindex (0,long w) i)) =
    T.lifted (KSDeck.tag w i) (x (0,long (KSDeck.erase w i)))
  rw [h]

end
end KSPlane