module

public import RankCompetition.TR05.BandRoute

/-!
A finite search for mode splits. A list records the sizes of the
remaining factors. Its multiset interpretation permits reordering and
deleting repeated modes without changing the tensor coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Search
variable {d a k t : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {l : List ℕ}

def FitsList (n : Fin d → ℕ) (S : Finset (Fin d)) (l : List ℕ) := S.val.map n = ↑l
def len (l : List ℕ) := (l.map (· - 1)).sum

theorem FitsList.card (h : FitsList n S l) : S.card = l.length := by
  simpa using congrArg Multiset.card h

theorem FitsList.total (h : FitsList n S l) : height n S = len l := by
  unfold FitsList at h
  rw [height,len,sum_eq_multiset_sum]
  change (S.val.map ((fun i => i-1) ∘ n)).sum = _
  rw [← Multiset.map_map,h,Multiset.map_coe]
  rfl

theorem FitsList.volume (h : FitsList n S l) : size n S = l.prod := by
  unfold FitsList at h
  rw [size,prod_eq_multiset_prod,h]
  rfl

theorem FitsList.remove (h : FitsList n S l) (ha : a ∈ l) :
    ∃ i ∈ S, n i = a ∧ FitsList n (S.erase i) (l.erase a) := by
  unfold FitsList at *
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp (show a ∈ S.val.map n by simpa [h] using ha)
  change i ∈ S at hi
  refine ⟨i,hi,rfl,?_⟩
  have he : (S.erase i).cons i (notMem_erase _ _) = S :=
    (cons_eq_insert _ _ _).trans (insert_erase hi)
  rw [← he,cons_val,Multiset.map_cons] at h
  rw [← Multiset.coe_erase,← h,Multiset.erase_cons_head]

theorem merged {i : Fin d} (hi : i ∈ S) (h : FitsList n (S.erase i) l)
    {q : ℕ} (hq : k ≤ n i*q) (hp : 0 < len l)
    (hm : k*2+q*(2*len l-1) ≤ l.prod) (hr : Route n (S.erase i) q) :
    Route n S k := by
  rw [← h.total] at hp hm
  rw [← h.volume] at hm
  simpa only [insert_erase hi] using Route.lift (notMem_erase i S) hq hp hm hr

def scan : ℕ → List ℕ → ℕ → Bool
  | 0,_,_ => false
  | t+1,l,k =>
    decide (3 ≤ l.length) &&
    (decide (k ≤ 1) || decide ((k-1+len l)*(2*len l+1) < l.prod) ||
      l.dedup.any fun c =>
        let r := l.erase c
        let q := (k+c-1)/c
        decide (k ≤ c*q) && decide (0 < len r) &&
          decide (k*2+q*(2*len r-1) ≤ r.prod) && scan t r q)

theorem scan_sound (h : FitsList n S l) (hs : scan t l k = true) :
    Route n S k := by
  induction t generalizing k S l with
  | zero => contradiction
  | succ t ih =>
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      List.any_eq_true,List.mem_dedup] at hs
    have hd : 3 ≤ S.card := by rw [h.card];exact hs.1
    rcases hs.2 with (hk | hu) | ⟨c,hc,⟨⟨hq,hp⟩,hm⟩,hr⟩
    · exact .drop hk (.first hd)
    · exact .start hd (by rw [h.total,h.volume];exact hu)
    obtain ⟨i,hi,rfl,he⟩ := h.remove hc
    exact merged hi he hq hp hm (ih he hr)

theorem full (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    FitsList n univ ((List.finRange d).map (n ∘ σ)) := by
  have he : (univ : Finset (Fin d)).val = (List.finRange d : Multiset (Fin d)) := by
    rw [← List.toFinset_finRange d]
    rw [List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange d)]
  unfold FitsList
  conv_lhs => rw [← map_univ_equiv σ,map_val,he,Multiset.map_map,Multiset.map_coe]
  rfl

end Search

end RankCompetition.TR05.Confluence.Band
