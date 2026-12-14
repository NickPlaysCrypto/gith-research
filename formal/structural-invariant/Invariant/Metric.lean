import Invariant.Geometry

namespace Invariant
open scoped Classical
variable {R : Type*} {edge : R → R → ℕ → Prop}

theorem Walk.reverse (sym : ∀ {a b n}, edge a b n → edge b a n) {a b n}
    (p : Walk edge a b n) : Walk edge b a n := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    have step := Walk.cons (sym e) (.nil _)
    simpa [Nat.add_comm] using ih.append step

theorem Walk.zero_eq (pos : ∀ {a b n}, edge a b n → 0 < n) {a b n}
    (p : Walk edge a b n) (zero : n = 0) : a = b := by
  cases p with
  | nil => rfl
  | cons e _ => have := pos e; omega

/-- A finite-valued metric requires reachability between all pairs. -/
@[instance_reducible] noncomputable def E1_metric (edge : R → R → ℕ → Prop)
    (connected : ∀ a b, ∃ n, Walk edge a b n)
    (sym : ∀ {a b n}, edge a b n → edge b a n)
    (pos : ∀ {a b n}, edge a b n → 0 < n) : MetricSpace R where
  dist a b := Nat.find (connected a b)
  dist_self a := by exact_mod_cast (Nat.eq_zero_of_le_zero (Nat.find_min' (connected a a) (.nil a)))
  dist_triangle a b c := by
    exact_mod_cast Nat.find_min' (connected a c)
      ((Nat.find_spec (connected a b)).append (Nat.find_spec (connected b c)))
  dist_comm a b := by
    exact_mod_cast le_antisymm
      (Nat.find_min' (connected a b) (Walk.reverse (edge := edge) sym (Nat.find_spec (connected b a))))
      (Nat.find_min' (connected b a) (Walk.reverse (edge := edge) sym (Nat.find_spec (connected a b))))
  eq_of_dist_eq_zero := by
    intro a b h
    apply (Nat.find_spec (connected a b)).zero_eq pos
    exact_mod_cast h

@[instance_reducible] noncomputable def E3_pseudometric {I X : Type*} [Fintype I]
    (Y : I → Type*) [∀ i, PseudoMetricSpace (Y i)] (f : ∀ i, X → Y i)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) : PseudoMetricSpace X where
  dist a b := ∑ i, w i * dist (f i a) (f i b)
  dist_self _ := by simp
  dist_comm a b := by simp only [dist_comm (f _ a) (f _ b)]
  dist_triangle a b c := E3_triangle w hw (fun i x y => dist (f i x) (f i y))
    (fun i x y z => dist_triangle (f i x) (f i y) (f i z)) a b c

end Invariant
