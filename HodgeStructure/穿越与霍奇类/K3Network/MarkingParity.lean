import MarkingForm

namespace K3Marking.Form

open Module LinearMap

variable {X : Type} [AddCommGroup X] [Module F X] (Q : Form X)

theorem cap_eq {A B : Submodule F X} (hA : Q.Singular A) (hB : Q.Singular B)
    {u x : X} (hx : x ∈ A ⊓ B) (hx1 : Q.b u x = 1) :
    Q.swing u A ⊓ B = (A ⊓ B) ⊓ LinearMap.ker (Q.b u) := by
  ext y
  rw [Submodule.mem_inf, Q.mem_swing, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hs, hy⟩
    have h0 : Q.b u y = 0 := by
      refine (bits _).resolve_right ?_
      intro h1
      have h := Q.singular_le hA hs x hx.1
      rw [Q.turn_apply, h1, one_smul, map_add, Q.singular_le hB hy x hx.2,
        zero_add, Q.sym, hx1] at h
      exact one_ne_zero h
    rw [Q.turn_apply, h0, zero_smul, add_zero] at hs
    exact ⟨⟨hs,hy⟩,h0⟩
  · rintro ⟨⟨ha,hb⟩,h0⟩
    rw [Q.turn_apply, h0, zero_smul, add_zero]
    exact ⟨ha,hb⟩

variable [FiniteDimensional F X] {d : ℕ}

theorem cut_rank (L : Submodule F X) {u x : X} (hx : x ∈ L) (hx1 : Q.b u x = 1) :
    finrank F ↥(L ⊓ LinearMap.ker (Q.b u)) + 1 = finrank F L := by
  let f := (Q.b u).domRestrict L
  have he : (LinearMap.ker f).map L.subtype = L ⊓ LinearMap.ker (Q.b u) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.2,hz⟩
    · exact fun h => ⟨⟨y,h.1⟩, h.2, rfl⟩
  have ht : f.range = ⊤ := by
    refine LinearMap.range_eq_top.mpr ?_
    intro a
    refine ⟨a • (⟨x,hx⟩ : L), ?_⟩
    rw [map_smul, show f ⟨x,hx⟩ = 1 from hx1, smul_eq_mul, mul_one]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [ht, finrank_top, finrank_self, add_comm] at h
  rwa [← he, Submodule.finrank_map_subtype_eq]

theorem gap (hd : finrank F X = 2*d) {A B : Submodule F X}
    (hA : Q.Maximal d A) (hB : Q.Maximal d B) {u : X} (hu : Q.q u = 1) :
    finrank F ↥(Q.swing u A ⊓ B) + 1 = finrank F ↥(A ⊓ B) ∨
    finrank F ↥(A ⊓ B) + 1 = finrank F ↥(Q.swing u A ⊓ B) := by
  by_cases h : ∃ x ∈ A ⊓ B, Q.b u x = 1
  · obtain ⟨x,hx,hx1⟩ := h
    left
    rw [Q.cap_eq hA.1 hB.1 hx hx1]
    exact Q.cut_rank _ hx hx1
  right
  have horth : u ∈ Q.b.orthogonal (A ⊓ B) := by
    intro x hx
    rw [Q.sym]
    exact (bits _).resolve_right fun h1 => h ⟨x,hx,h1⟩
  rw [Q.ortho_meet hd hA hB] at horth
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp horth
  rw [Q.polar, hA.1 a ha, hB.1 b hb, zero_add, zero_add] at hu
  have h1 : Q.b (a+b) b = 1 := by
    rw [map_add, LinearMap.add_apply, Q.alt, add_zero, hu]
  have hmem : b ∈ Q.swing (a+b) A ⊓ B := by
    refine ⟨(Q.mem_swing _ _ _).mpr ?_,hb⟩
    rwa [Q.turn_apply, h1, one_smul, add_left_comm, twice, add_zero]
  have hn : Q.q (a+b) = 1 := by
    rw [Q.polar, hA.1 a ha, hB.1 b hb, zero_add, zero_add, hu]
  have hcap := Q.cap_eq (Q.swing_maximal hn hA).1 hB.1 hmem h1
  rw [Q.swing_invol] at hcap
  rw [hcap]
  exact Q.cut_rank _ hmem h1

def follow (M : Submodule F X) : List X → Submodule F X
  | [] => M
  | u :: us => Q.swing u (follow M us)

theorem parity (hd : finrank F X = 2*d) {A B : Submodule F X}
    (hA : Q.Maximal d A) (hB : Q.Maximal d B)
    (us : List X) (hv : ∀ u ∈ us, Q.q u = 1) :
    Q.Maximal d (Q.follow A us) ∧
    finrank F ↥(Q.follow A us ⊓ B) % 2 = (finrank F ↥(A ⊓ B) + us.length) % 2 := by
  induction us with
  | nil => exact ⟨hA, rfl⟩
  | cons u us ih =>
    have h1 := hv u (List.mem_cons_self ..)
    obtain ⟨hm,hp⟩ := ih fun v h => hv _ (List.mem_cons_of_mem _ h)
    rw [follow, List.length_cons]
    refine ⟨Q.swing_maximal h1 hm,?_⟩
    rcases Q.gap hd hm hB h1 with h|h <;> omega

def FixesSign (M : Submodule F X) : Prop :=
  ∀ us : List X, (∀ u ∈ us, Q.q u = 1) → Q.follow M us = M → us.length % 2 = 0

theorem criterion (hd : finrank F X = 2*d) (M : Submodule F X)
    (h : finrank F M ≤ d) : Q.FixesSign M ↔ Q.Maximal d M := by
  constructor
  · intro hf
    by_contra hn
    obtain ⟨u,hu,h1⟩ := Q.witness hd M h hn
    have he : Q.follow M [u] = M := by
      rw [follow, follow]
      ext x
      rw [Q.mem_swing]
      have fix : ∀ y ∈ M, Q.turn u y = y := by
        intro y hy
        rw [Q.turn_apply, Q.sym, hu y hy, zero_smul, add_zero]
      constructor
      · intro hx
        have hfx := fix _ hx
        rw [Q.turn_invol] at hfx
        exact hfx.symm ▸ hx
      · intro hx
        rwa [fix x hx]
    have bad := hf [u] (by simpa using h1) he
    exact (by decide : ¬ [()].length % 2 = 0) bad
  · intro hm us hv he
    have hp := (Q.parity hd hm hm us hv).2
    rw [he] at hp
    omega

theorem twenty (hd : finrank F X = 20) (M : Submodule F X)
    (h : finrank F M ≤ 10) :
    Q.FixesSign M ↔ Q.Singular M ∧ finrank F M = 10 :=
  Q.criterion (d := 10) hd M h

end K3Marking.Form
