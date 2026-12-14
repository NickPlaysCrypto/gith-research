import Layers
open Finset
namespace GroupCutoff.Strategy.Layer
variable {n : ℕ} {V J A q : Items n} {ps : List (Items n)} {m : ℕ}

def unmet (J : Items n) (ps : List (Items n)) := ps.toFinset.filter fun p => Disjoint J p

theorem smallCover (h : ∀ p ∈ unmet J ps, ¬ Disjoint V p) :
    ∃ A, Cover V J ps A ∧ A.card ≤ (unmet J ps).card := by
  classical
  let S := unmet J ps
  by_cases zero : S = ∅
  · refine ⟨∅,⟨empty_subset _,?_⟩,by simp⟩
    intro p a j
    have e : p ∈ S := mem_filter.mpr ⟨List.mem_toFinset.mpr a,j⟩
    rw [zero] at e
    exact False.elim (notMem_empty _ e)
  obtain ⟨p,ph⟩ := nonempty_iff_ne_empty.mpr zero
  obtain ⟨x,_,_⟩ := not_disjoint_iff.mp (h p ph)
  let : Nonempty (Fin n) := ⟨x⟩
  have picker : ∀ p ∈ S, ∃ x, x ∈ V ∧ x ∈ p := fun p a => not_disjoint_iff.mp (h p a)
  choose! f hv hp using picker
  refine ⟨S.image f,⟨?_,?_⟩,card_image_le⟩
  · intro w a
    obtain ⟨p,b,rfl⟩ := mem_image.mp a
    exact hv p b
  intro p a j
  have b : p ∈ S := mem_filter.mpr ⟨List.mem_toFinset.mpr a,j⟩
  exact not_disjoint_iff.mpr ⟨f p,mem_image_of_mem f b,hp p b⟩

/-- Before enough distinct unhit positives have accumulated, the only
obstructions are a shortage of exterior sites or an empty exterior edge. -/
theorem early (few : (unmet J ps).card ≤ m) :
    Live V J ps m ↔ m ≤ V.card ∧ ∀ p ∈ unmet J ps, ¬ Disjoint V p := by
  constructor
  · rintro ⟨A,h,rfl⟩
    refine ⟨card_le_card h.1,?_⟩
    intro p a t
    obtain ⟨b,j⟩ := mem_filter.mp a
    exact h.2 p (List.mem_toFinset.mp b) j (Disjoint.mono_left h.1 t)
  rintro ⟨room,all⟩
  obtain ⟨A,a,c⟩ := smallCover all
  exact criterion.mpr ⟨room,A,a,c.trans few⟩

theorem late (live : Live V J ps m) (ext : ¬ Disjoint V q)
    (gone : ¬ Live V J (q::ps) m) : m ≤ (unmet J ps).card := by
  obtain ⟨A,a,c⟩ := smallCover fun p h => by
    obtain ⟨B,b,_⟩ := live
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact fun bad => b.2 p (List.mem_toFinset.mp u) v (Disjoint.mono_left b.1 bad)
  exact ((positiveLoss live ext gone).2 A a).1.trans c
end GroupCutoff.Strategy.Layer
