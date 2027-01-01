import PcSigned

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

theorem mixed_path {n : ℕ} (a : Closed L)
    (b : f 0 ∈ L) (c : f 1 ∈ L ∨ Acts L (f 1) ∧ f 1*f 0*f 1 = 0)
    (d : ∀ i, 2 ≤ i → i ≤ n+1 → f i ∈ L ∨ Acts L (f i))
    (e : ∀ i, 2 ≤ i → i ≤ n+1 → f i*f 0=0 ∧ f 0*f i=0) :
    Signed L (ordered f (n+1)) (reverse f (n+1)) := by
  induction n with
  | zero =>
    rcases c with h|⟨h,u⟩
    · exact Or.inr (a b h)
    · have r := L.sub_mem (h _ b) b
      rw [shift,u,add_zero,add_comm] at r
      exact Or.inl r
  | succ m ih =>
    have z := ih (fun i hi gi => d i hi (by omega)) (fun i hi gi => e i hi (by omega))
    obtain ⟨p,q⟩ := e (m+1+1) (by omega) le_rfl
    have v := kill_ordered (f:=f) _ p (m+1)
    have w := kill_reverse (f:=f) _ q (m+1)
    rcases d (m+1+1) (by omega) le_rfl with h|h
    · exact by_com a z h v w
    · exact by_flip z h v w

end PencilChain
