import Project
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d a e : ℕ} {U A Q X B : Items n} {ps : Finset (Items n)}
  {s : Strategy n}

/-- A prefix of the actual run on X. The last two indices are elapsed
negative or redundant answers and the number of new pools still to open. -/
inductive ForcedPath (d : ℕ) (X : Items n) :
    Strategy n → Items n → Items n → Finset (Items n) → ℕ → ℕ → Prop where
  | stop {s U A ps e : _}
      (v : Islands U A ps) (eq : d = A.card + ps.card)
      (m : fitsIslands U A ps d X) (lim : e+2 ≤ d) :
      ForcedPath d X s U A ps e 0
  | idle {Q l r U A ps e f : _} (hit : ¬Disjoint Q A)
      (ans : ¬Disjoint X Q) (tail : ForcedPath d X r U A ps (e+1) f) :
      ForcedPath d X (test Q l r) U A ps e f
  | retireOne {Q l r U A ps e f D x : _} (m : D ∈ ps) (xd : x ∈ D) (xq : x ∈ Q)
      (ans : ¬Disjoint X Q)
      (tail : ForcedPath d X r U (insert x A) (ps.erase D) e f) :
      ForcedPath d X (test Q l r) U A ps e f
  | skip {Q l r U A ps e f : _} (off : avoidsAll Q A ps)
      (room : 3*d+2 ≤ (U \ Q).card + 2*(e+1))
      (ans : Disjoint X Q) (tail : ForcedPath d X l (U \ Q) A ps (e+1) f) :
      ForcedPath d X (test Q l r) U A ps e f
  | openPool {Q l r U A ps e f : _} (off : avoidsAll Q A ps)
      (large : 3 ≤ (U ∩ Q).card) (expensive : (U \ Q).card + 2*(e+1) < 3*d+2)
      (lim : e < A.card + ps.card)
      (spare : 1 < A.card + ps.card → ps.Nonempty → e+2 ≤ A.card+ps.card)
      (ans : ¬Disjoint X Q)
      (tail : ForcedPath d X r U A (insert (U ∩ Q) ps) e f) :
      ForcedPath d X (test Q l r) U A ps e (f+1)

/-- Pressure forces another disjoint positive pool before the test
budget or the space needed by the smaller unrestricted layer runs out. -/
theorem force_pools (v : Islands U A ps) (ok : atIslands s U A ps d)
    (sz : a = A.card + ps.card) (pa : 0 < a) (ad : a ≤ d) (ea : e ≤ a)
    (lim : a = d → e+2 ≤ d)
    (space : 3*d+2 ≤ U.card + 2*e)
    (budget : a+A.card+e+s.height+1 ≤ 3*d)
    (rows : ∀ j, 0 < j → j < d → row n j) :
    ∃ X, fitsIslands U A ps d X ∧ ForcedPath d X s U A ps e (d-a) := by
  induction s generalizing U A ps a e with
  | leaf g =>
    by_cases eq : a = d
    · obtain ⟨X,m⟩ := island_witness v
      rw [show A.card + ps.card = d by omega] at m
      rw [show d-a=0 by omega]
      exact ⟨X,m,.stop v (by omega) m (lim eq)⟩
    have r := island_pressure v ok sz (by omega) ea space budget (rows _ (by omega) (by omega))
    simp [height] at r
  | test Q l r il ir =>
    by_cases eq : a = d
    · obtain ⟨X,m⟩ := island_witness v
      rw [show A.card + ps.card = d by omega] at m
      rw [show d-a=0 by omega]
      exact ⟨X,m,.stop v (by omega) m (lim eq)⟩
    have lt : a < d := by omega
    have press := (island_pressure v ok sz lt ea space budget (rows _ (by omega) (by omega))).1
    have spare : 1 < A.card+ps.card → ps.Nonempty → e+2 ≤ A.card+ps.card := by
      intro many live
      have := spare_step v ok sz lt live (by omega) (rows _ (by omega) (by omega))
      omega
    simp only [height] at budget
    have pos (Y : Items n) (m : fitsIslands U A ps d Y) (yes : ¬Disjoint Y Q) :
        r.result Y = Y := by simpa only [result,if_neg yes] using ok Y m
    by_cases hit : ¬Disjoint Q A
    · have yes (Y : Items n) (m : fitsIslands U A ps d Y) : ¬Disjoint Y Q :=
        fun bad => hit (Disjoint.mono_right m.2.2.1 bad.symm)
      have ro : atIslands r U A ps d := fun Y m => pos Y m (yes Y m)
      obtain ⟨X,m,tail⟩ := ir v ro sz pa ad (e := e+1) (by omega) (by omega)
        (by omega) (by omega)
      exact ⟨X,m,.idle hit (yes X m) tail⟩
    by_cases touch : ∃ D ∈ ps, ¬Disjoint Q D
    · obtain ⟨D,mp,hp⟩ := touch
      obtain ⟨i,iq,id⟩ := not_disjoint_iff.mp hp
      have fresh := disjoint_left.mp (v.avoid D mp) id
      have val := retire v mp id
      have yes (Y : Items n) (m : fitsIslands U (insert i A) (ps.erase D) d Y) :
          ¬Disjoint Y Q :=
        not_disjoint_iff.mpr ⟨i,m.2.2.1 (mem_insert_self ..),iq⟩
      have ro : atIslands r U (insert i A) (ps.erase D) d :=
        fun Y m => pos Y (retired_input mp id m) (yes Y m)
      have ce := card_insert_of_notMem fresh
      have pe := card_erase_of_mem mp
      have := card_pos.mpr ⟨D,mp⟩
      obtain ⟨X,m,tail⟩ := ir val ro (a := a) (by omega) pa ad ea lim space (by omega)
      exact ⟨X,retired_input mp id m,.retireOne mp id iq (yes X m) tail⟩
    have off : avoidsAll Q A ps := ⟨not_not.mp hit,fun D m => not_not.mp
      (fun bad => touch ⟨D,m,bad⟩)⟩
    by_cases room : 3*d+2 ≤ (U \ Q).card + 2*(e+1)
    · have back (Y : Items n) (m : fitsIslands (U \ Q) A ps d Y) :
          fitsIslands U A ps d Y := ⟨m.1.trans sdiff_subset,m.2⟩
      have lo : atIslands l (U \ Q) A ps d := by
        intro Y m
        have miss := (subset_sdiff.mp m.1).2
        simpa only [result,if_pos miss] using ok Y (back Y m)
      obtain ⟨X,m,tail⟩ := il (negative_islands v off) lo sz pa ad (e := e+1)
        (by omega) (by omega) room (by omega)
      exact ⟨X,back X m,.skip off room (subset_sdiff.mp m.1).2 tail⟩
    have := card_inter_add_card_sdiff U Q
    have big : 3 ≤ (U ∩ Q).card := by omega
    obtain ⟨new,val⟩ := fresh_islands v off big
    have back (Y : Items n) (m : fitsIslands U A (insert (U ∩ Q) ps) d Y) :
        fitsIslands U A ps d Y :=
      ⟨m.1,m.2.1,m.2.2.1,fun p mp => m.2.2.2 p (mem_insert_of_mem mp)⟩
    have yes (Y : Items n) (m : fitsIslands U A (insert (U ∩ Q) ps) d Y) :
        ¬Disjoint Y Q :=
      fun bad => m.2.2.2 (U ∩ Q) (mem_insert_self ..) (Disjoint.mono_right inter_subset_right bad)
    have ro : atIslands r U A (insert (U ∩ Q) ps) d := fun Y m => pos Y (back Y m) (yes Y m)
    have := card_insert_of_notMem new
    obtain ⟨X,m,tail⟩ := ir val ro (a := a+1) (e := e) (by omega)
      (by omega) (by omega) (by omega) (by omega) space (by omega)
    rw [show d-a = (d-(a+1))+1 by omega]
    exact ⟨X,back X m,.openPool off big (by omega) (by omega) spare (yes X m) tail⟩

theorem triple_path (size : U.card = 3*d+2) (bu : B ⊆ U) (tr : B.card = 3)
    (ad : 1 < d) (rows : ∀ j, 0 < j → j < d → row n j)
    (sol : ∀ X ∈ family U d [B], s.result X = X) (short : s.height+2 ≤ 3*d) :
    ∃ X ∈ family U d [B], ForcedPath d X s U ∅ {B} 0 (d-1) := by
  have v : Islands U ∅ {B} := by
    constructor <;> simp [bu,tr]
  have equiv (X : Items n) : fitsIslands U ∅ {B} d X ↔ X ∈ family U d [B] := by
    simp [fitsIslands,family_iff]
  have ok : atIslands s U ∅ {B} d := fun X m => sol X ((equiv X).mp m)
  obtain ⟨X,m,tail⟩ := force_pools v ok (a := 1) (e := 0) (by simp)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by simp;omega) rows
  exact ⟨X,(equiv X).mp m,tail⟩

end GroupCutoff.Strategy.Global
