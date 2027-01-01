import CaTop

namespace CanonicalRows

variable {ι κ V W A B K : Type} [DecidableEq ι] [DecidableEq κ] [Ring A] [Ring B] [Field K]
    [Algebra K A] [Algebra K B]

variable (X : Model ι V A K) (Y : Model κ W B K)

theorem transport [CharZero K] (F : W → V) (e : K)
    (pair : ∀ w v, X.pair (F w) (F v) = e * Y.pair w v)
    (m : ℕ) (x : List V) (lx : x.length = 2*m) (sx : X.genusLess = m+Y.genusLess)
    (orth : ∀ v ∈ x, ∀ w, X.pair v (F w) = 0)
    (t n : ℕ) (l : List W) (len : l.length = 2*n) (sz : t+n=Y.genusLess) :
    e^t * measure X t (x ++ l.map F) =
      (-1)^m * e^Y.genusLess * pf X.pair m x * measure Y t l := by
  have a : (x ++ l.map F).length = 2*(m+n) := by
    rw [List.length_append,List.length_map]; omega
  have h : ∀ v ∈ x, ∀ w ∈ l.map F, X.pair v w = 0 := by
    intro v hv z hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact orth v hv w
  rw [compute X t _ _ a (by omega),compute Y t n l len sz,
      pf_split _ _ _ _ _ lx h,pf_scale Y.pair X.pair F e pair n l len,
      ← sz,pow_add,pow_add]
  ring

end CanonicalRows
