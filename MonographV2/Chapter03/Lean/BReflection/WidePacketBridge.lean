module
public import BReflection.WidePacketShift
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet

/-- Transport the already checked prefix of the sparse proof, with the same
ordered list of original generators, into the dense coefficient evaluator. -/
theorem of_node {s : Scheme} (hs : Valid s) (v raw idx w : ℕ)
    (h : pack s idx (unpackSPoly s.fuel raw) = some (v,w))
    (hw : w < B) (hm : v &&& s.coeffMask = v)
    (hv : NodeZeroSound s.p s.n s.fuel s.orig raw) : Good s v := by
  refine ⟨bound_mask hs.2.1 hm, ?_⟩
  intro A _ hp x ho
  exact (pack_sound s x _ _ _ _ h hw).2.trans
    (hv hp x ho _ (List.mem_singleton.mpr rfl))

#print axioms of_node
end MultiplicationBudget.BReflection.TransferWide.Packet
