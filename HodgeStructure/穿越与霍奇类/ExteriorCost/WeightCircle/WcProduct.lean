import WcSecond

noncomputable section
namespace WeightCircle
variable {ι : Type} [Fintype ι] (X : ι → Row)

def length := (∑ i, (X i).total)/2
def width := ∑ i, (X i).budget
def highJet := Jet.batch (fun i => (X i).after)
def lowJet := Jet.batch (fun i => (X i).before)

theorem nonempty (h : 0 < length X) : ∃ i, 0 < (X i).total := by
  by_contra! f
  have k := Finset.sum_nonpos (s := Finset.univ) fun i _ => f i
  unfold length at h
  linarith

theorem wide (h : 0 < length X) : 0 < width X := by
  obtain ⟨i,_⟩ := nonempty X h
  exact Finset.sum_pos' (fun k _ => (X k).big.le)
    ⟨i,Finset.mem_univ i,(X i).big⟩

theorem epsPos (h : 0 < length X) : 0 < ∑ i, (X i).extra := by
  obtain ⟨i,k⟩ := nonempty X h
  exact Finset.sum_pos' (fun j _ => (X j).mild)
    ⟨i,Finset.mem_univ i,div_pos k (by linarith [(X i).high])⟩

theorem combine :
    4 * length X ^ 2 ≤ (∑ i, (X i).cost)*width X := by
  have b := block (fun i => (X i).cost) (fun i => (X i).budget)
    (fun i => (X i).total) (fun i j => (X i).pair (X j))
  unfold width length
  linarith only [b]

end WeightCircle
