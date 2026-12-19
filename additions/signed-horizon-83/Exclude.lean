import Linear
namespace Window
open PowerSeries ModCut

/-- A flat coefficient is zero if even and a sign if odd. -/
lemma output_signs {a : Stream} {ks : List ℕ} {z lo len n : ℕ}
    (ok : Correct a n ks z) (hg : Flat (series a ks) n) (size : lo+len ≤ n) :
    Signs (outputs (parity z lo len))
      (val (series a ks) lo - val (series a ks) (lo+len)) := by
  induction len with
  | zero => simp [parity,outputs,Signs]
  | succ len ih =>
    have hi : lo+len < n := by omega
    have hh := hg _ hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    have par := ok _ hi
    have prev := ih hi.le
    unfold parity outputs at *
    rw [show lo+len.succ = (lo+len)+1 by omega, val_succ, List.range'_concat,
      List.filter_append,List.map_append,one_mul]
    rw [show ∀ x y z : ℤ, x-(y+z) = (x-y)+(-z) by intros; ring]
    apply prev.add
    simp only [List.filter_cons,List.filter_nil,← par]
    rcases hh with hh|hh|hh <;> rw [hh] <;> simp [Signs]

theorem exclude {a : Stream} (ha : UnitSigns a) (ks : List ℕ)
    {lo len z : ℕ} (hl : 0 < lo) (hw : len ≤ lo)
    (ok : Correct a (lo+len) ks z)
    (t : ModCut.Tree) (test : valid lo len (parity z lo len) (pack a lo ks) t = true) :
    ¬ Flat (series a ks) (lo+len) := by
  intro hg
  obtain ⟨s,hs,eq⟩ := linearize ha hl hw ks 1
  rw [one_mul,one_mul] at eq
  have h := hs.add (output_signs ok hg le_rfl)
  have hmod := eq.symm.trans (product_mod a ks (by omega) le_rfl)
  have res := hmod.add_right (val (series a ks) lo - val (series a ks) (lo+len))
  rw [add_assoc, add_sub_cancel] at res
  have hbound := val_bound hg (lo-1) (by omega)
  rw [Nat.sub_add_cancel hl] at hbound
  exact sound (pow_pos pos _) t _ test h hbound res
end Window
