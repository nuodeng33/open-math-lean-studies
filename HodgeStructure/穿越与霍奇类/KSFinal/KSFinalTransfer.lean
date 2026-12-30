import KSFinalPowers

open scoped TensorProduct
open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}
namespace Frame
variable (B : Frame Q n) [Invertible (2 : K)]


variable {k : ℕ}

abbrev Tensors (K M : Type*) [Field K] [AddCommGroup M] [Module K M]
    (p : Fin k → Index n) :=
  ⨂[K] j, TensorPower K (p j).2.val M

def takeBlocks (p : Fin k → Index n) :
    TensorPower K k (Module.End K (even Q)) →ₗ[K] Tensors K M p :=
  PiTensorProduct.map fun j => B.down (p j)

def joinBlocks (p : Fin k → Index n) :
    Tensors K M p →ₗ[K] TensorPower K k (Module.End K (even Q)) :=
  PiTensorProduct.map fun j => B.up (p j)

def actBlocks (p : Fin k → Index n) (g : spinGroup Q) : Module.End K (Tensors K M p) :=
  PiTensorProduct.map fun j => onPower (spinAction g).toLinearMap (p j).2.val

theorem take_transport (p : Fin k → Index n) (g : spinGroup Q)
    (x : TensorPower K k (Module.End K (even Q))) :
    actBlocks p g (B.takeBlocks p x) = B.takeBlocks p (onPower (spinConj g) k x) :=
  tensor_intertwine (p := p) B.down (spinConj g)
    (fun i => onPower (spinAction g).toLinearMap i.2.val) (fun i => B.down_transport i g) x

theorem join_transport (p : Fin k → Index n) (g : spinGroup Q) (x : Tensors K M p) :
    onPower (spinConj g) k (B.joinBlocks p x) = B.joinBlocks p (actBlocks p g x) :=
  tensor_intertwine_back (p := p) B.up (spinConj g)
    (fun i => onPower (spinAction g).toLinearMap i.2.val) (fun i => B.up_transport i g) x

variable [CharZero K]

theorem recover (x : TensorPower K k (Module.End K (even Q))) :
    (∑ p : Fin k → Index n, B.joinBlocks p (B.takeBlocks p x)) = x :=
  resolve_tensor k B.up B.down B.all_blocks x

/-- For an arbitrary simultaneous stabilizer, the invariant input is an explicit
    finite sum of returned invariant tensors in ordinary tensor powers, grouped by
    the degree in each slot. The algebraic group need not be reductive. -/
theorem fixed_tensor_iff (H : Set (spinGroup Q)) (x : TensorPower K k (Module.End K (even Q))) :
    (∀ g ∈ H, onPower (spinConj g) k x = x) ↔
    (∀ p : Fin k → Index n, ∀ g ∈ H, actBlocks p g (B.takeBlocks p x) = B.takeBlocks p x) := by
  constructor
  · intro h p g hg
    rw [B.take_transport, h g hg]
  · intro h g hg
    calc
      _ = onPower (spinConj g) k (∑ p, B.joinBlocks p (B.takeBlocks p x)) := by
          rw [B.recover]
      _ = x := by
          rw [map_sum]
          simp only [B.join_transport, h _ g hg, B.recover]

/-- Membership after transfer only needs the images of invariant block tensors.
    The conclusion concerns the original tensor, not merely its projections. -/
theorem transfer (H : Set (spinGroup Q)) (R : Submodule K (TensorPower K k (Module.End K (even Q))))
    (hs : ∀ (p : Fin k → Index n) (y : Tensors K M p),
      (∀ g ∈ H, actBlocks p g y = y) → B.joinBlocks p y ∈ R)
    (x : TensorPower K k (Module.End K (even Q)))
    (hx : ∀ g ∈ H, onPower (spinConj g) k x = x) : x ∈ R := by
  rw [← B.recover x]
  exact R.sum_mem fun p _ => hs p _ ((B.fixed_tensor_iff H x).mp hx p)

end Frame
end
end KSFinal
