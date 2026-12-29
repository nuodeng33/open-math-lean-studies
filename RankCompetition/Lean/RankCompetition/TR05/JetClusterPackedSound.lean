module

public import RankCompetition.TR05.JetClusterPackedRead

/-!
A true check yields a real cluster plan with all its local and global bounds.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Cluster.Packed

open Batches
namespace Sheet
variable {a b r : ℕ} {s : Sheet}

theorem sound (h : s.verified a b r = true) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin s.rows) T), D.Ready a b r := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,ht⟩,hf⟩,hr⟩,hh⟩,hu⟩,hw⟩,hj⟩ := h
  have hv := ht.trans_lt hr
  let F := s.perm hp hu
  let B := s.batch hp
  have he (i : Fin s.rows) : F i ≠ i := fun e => (s.unpack hu i).2.2 (congrArg Fin.val e)
  refine Batches.build B F he (fun i => s.size i) (fun i => s.charge i)
    (fun i => s.width i) (fun i => s.fee i) ?_ ?_ ?_ ?_ ?_
  · exact (Twin.Check.mass s.mass _).trans ht
  · exact (Twin.Check.mass s.copies _).trans_lt hf
  · intro i
    obtain ⟨hx,hy⟩ := s.outgoing hp hv hh i
    exact ⟨hx,hy,s.incoming hp hv hh i⟩
  · intro i
    have hl := Twin.Check.all hw i.val i.isLt
    simp only [enough,Bool.and_eq_true,decide_eq_true_eq] at hl
    exact ⟨hl.1.1.1,hl.1.1.2,hl.1.2,hl.2⟩
  intro e _
  have hl := Twin.Check.all hj e.val e.isLt
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at hl
  refine ⟨hl.1.1,hl.1.2,?_⟩
  intro hs
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hl.2.resolve_left (not_le.mpr hs)
  exact ⟨fun he => h₁ (congrArg Fin.val he),fun he => h₂ (congrArg Fin.val he),h₃⟩

end Sheet

end RankCompetition.TR05.Jet.Cluster.Packed
