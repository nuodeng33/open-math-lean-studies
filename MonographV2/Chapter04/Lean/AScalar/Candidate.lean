module

public import AScalar.Move

/-! MEAN-PAIR. The variables in (5), with the scalar image and its genuinely attainable correction. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


structure Candidate where
  mean : ℝ[X]
  diff : ℝ[X]
  readout : ℝ[X]
  weight : ℝ
  scale : ℝ
  shift : ℝ
  hm : Centered 16 mean
  hd : Centered 12 diff
  hg : guarded mean diff
  hw : readout ∈ supplied mean diff
  hk : 0 < weight
  hs : scale ≠ 0

def Candidate.image (z : Candidate) :=
  act z.scale z.shift (scalar z.mean z.diff z.readout z.weight)

def Candidate.realization (z : Candidate) :=
  act z.scale z.shift (scalar (clean z.mean z.diff) z.diff z.readout z.weight)

def Candidate.R (z : Candidate) := resR z.mean z.diff

lemma Candidate.path (z : Candidate) : Path z.realization :=
  corrected_path z.hm z.hd z.hg z.hw z.hk z.hs _

lemma Candidate.exact_path (z : Candidate) (hz : z.R = 0) : Path z.image := by
  have h := z.path
  rw [realization,clean_fixed hz] at h
  exact h

theorem Frame.candidate (x : Frame) (h : x.Regular) (hα : α ≠ 0) (t : ℝ) :
    ∃ z : Candidate, z.R = 0 ∧ z.image = act α t x.output := by
  obtain ⟨hg,hw⟩ := x.guarded_pair h
  refine ⟨⟨x.M,x.D,x.W,x.c^2,α,t,x.M_center,x.D_center,hg,hw,sq_pos_of_ne_zero h.1,hα⟩,
    x.fit.1,?_⟩
  rw [x.output_eq h.1]
  rfl

def seed : Frame :=
  ⟨stem 0 0 0,stem_center _ _ _,0,0,0,0,0,0,0,0,0,0,0,0,0,
    E.zero_mem,(addRow E _).zero_mem,E.zero_mem,(addRow E _).zero_mem⟩

theorem candidate_exists : ∃ z : Candidate, z.R = 0 := by
  obtain ⟨t,ht⟩ := seed.nearby.exists
  obtain ⟨z,hz,_⟩ := (seed.vary t).candidate ht one_ne_zero 0
  exact ⟨z,hz⟩

end
end MultiplicationBudget.AScalar
