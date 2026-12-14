import Bound
namespace GroupCutoff.Strategy.Profile
inductive Task where
  | deny : ℕ → ℕ → Profile → Task
  | area : ℕ → ℕ → Profile → Profile → Profile → Task

def conclusion : Task → Prop
  | .deny d h w => Bad d h w
  | .area d h w l r => Block d h w l r

inductive Script where
  | c
  | u : ℕ → Script → Script
  | link
  | t : Script → Script
  | a : Script → Script
  | b : Script → Script
  | s : ℕ → ℕ → Script → Script → Script
open Script

abbrev Claim := ℕ × ℕ × Profile
def Good (db : List Claim) := ∀ x ∈ db, Bad x.1 x.2.1 x.2.2

theorem nilGood : Good [] := by simp [Good]
theorem consGood {db : List Claim} {d h : ℕ} {w : Profile} (g : Bad d h w) (k : Good db) :
    Good ((d,h,w)::db) := by
  intro x hx
  rcases List.mem_cons.mp hx with e|e
  · subst x; exact g
  · exact k _ e

def accept (db : List Claim) : Script → Task → Bool
  | c, .deny d h w => decide (2^h < populations d w.height w)
  | link, .deny d h w => db.any fun x => decide (x.1 = d ∧ h ≤ x.2.1 ∧ x.2.2 = w)
  | u i z, .deny d h w => decide (0 < d ∧ 0 < atMask w i) &&
      accept db z (.deny (d-1) (charge h (atMask w i)) (removeFirst (project w i)))
  | t z, .deny d h w => decide (0 < h) && accept db z (.area d (h-1) w w.zeros w.zeros)
  | a z, .area d h _ l _ => accept db z (.deny d h l)
  | b z, .area d h w _ r => accept db z (.deny d h (node (diff w r) r))
  | s i k x y, .area d h w l r =>
      accept db x (.area d h w (put l i (atMask w i + 1 - k)) r) &&
      accept db y (.area d h w l (put r i k))
  | _, _ => false

theorem sound {db : List Claim} (g : Good db) (p : Script) (x : Task)
    (v : accept db p x = true) : conclusion x := by
  induction p generalizing x with
  | c =>
    cases x with
    | deny => exact cap v
    | area => contradiction
  | link =>
    cases x with
    | area => contradiction
    | deny d h w =>
      simp only [accept,List.any_eq_true,decide_eq_true_eq] at v
      obtain ⟨⟨d',h',w'⟩,mem,rfl,b,rfl⟩ := v
      exact relax (g _ mem) b
  | u i z ih =>
    cases x with
    | area => contradiction
    | deny d h w =>
      simp only [accept,Bool.and_eq_true] at v
      exact disclose i v.1 (ih _ v.2)
  | t z ih =>
    cases x with
    | area => contradiction
    | deny d h w =>
      cases h with
      | zero => simp [accept] at v
      | succ h =>
        rw [accept,Bool.and_eq_true] at v
        exact ruledOut (ih _ v.2)
  | a z ih =>
    cases x with
    | deny => contradiction
    | area d h w l r => exact neg (ih (.deny d h l) v)
  | b z ih =>
    cases x with
    | deny => contradiction
    | area d h w l r => exact pos (ih (.deny d h (node (diff w r) r)) v)
  | s i k x y ih jh =>
    cases x with
    | deny => contradiction
    | area d h w l r =>
      rw [accept,Bool.and_eq_true] at v
      exact cut i k (ih _ v.1) (jh _ v.2)

theorem certified {d h : ℕ} {w : Profile} {db : List Claim} (g : Good db) (p : Script)
    (v : accept db p (.deny d h w) = true) : Bad d h w := sound g p _ v
#print axioms certified
end GroupCutoff.Strategy.Profile
