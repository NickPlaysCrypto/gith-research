import Mathlib

namespace Invariant
open scoped Classical

/-- Parallel directed edges are allowed. The third index is the edge's natural cost. -/
inductive Walk {R : Type*} (edge : R → R → ℕ → Prop) : R → R → ℕ → Prop
  | nil (a) : Walk edge a a 0
  | cons {a b c n m} : edge a b n → Walk edge b c m → Walk edge a c (n+m)

namespace Walk
variable {R : Type*} {edge : R → R → ℕ → Prop}
theorem append {a b c n m} (p : Walk edge a b n) (q : Walk edge b c m) :
    Walk edge a c (n+m) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => simpa [Nat.add_assoc] using Walk.cons e (ih q)
end Walk

noncomputable def distance {R : Type*} (edge : R → R → ℕ → Prop) (a b : R) : WithTop ℕ := by
  classical
  exact if h : ∃ n, Walk edge a b n then ↑(Nat.find h) else ⊤

theorem E1_min {R : Type*} {edge : R → R → ℕ → Prop} {a b : R}
    (h : ∃ n, Walk edge a b n) :
    distance edge a b = ↑(Nat.find h) ∧ Walk edge a b (Nat.find h) := by
  classical
  exact ⟨by simp [distance,h], Nat.find_spec h⟩

theorem E1_le_walk {R : Type*} {edge : R → R → ℕ → Prop} {a b n} (p : Walk edge a b n) :
    distance edge a b ≤ ↑n := by
  classical
  have h := E1_min (Exists.intro n p)
  rw [h.1]
  exact_mod_cast Nat.find_min' (Exists.intro n p) p

theorem E1_refl {R : Type*} (edge : R → R → ℕ → Prop) (a : R) : distance edge a a = 0 :=
  le_antisymm (E1_le_walk (.nil a)) zero_le

theorem E1_triangle {R : Type*} (edge : R → R → ℕ → Prop) (a b c : R) :
    distance edge a c ≤ distance edge a b + distance edge b c := by
  classical
  by_cases hab : ∃ n, Walk edge a b n
  · by_cases hbc : ∃ n, Walk edge b c n
    · rw [(E1_min hab).1, (E1_min hbc).1, ← Nat.cast_add]
      exact E1_le_walk ((E1_min hab).2.append (E1_min hbc).2)
    · simp [distance, hbc]
  · simp [distance, hab]

/-- A small proof calculus with axioms and binary inference rules, indexed by its judgments. -/
inductive Derivation {J : Type*} (base : J → Prop) (rule : J → J → J → Prop) : J → Type _
  | leaf {j} : base j → Derivation base rule j
  | branch {i j k} : rule i j k → Derivation base rule i → Derivation base rule j →
      Derivation base rule k

def Derivation.size {J base rule j} (p : @Derivation J base rule j) : ℕ :=
  match p with
  | .leaf _ => 1
  | .branch _ l r => l.size + r.size + 1

/-- A representation denotes a judgment with at least one proof in this calculus. -/
structure Calculus (R J : Type*) where
  base : J → Prop
  rule : J → J → J → Prop
  goal : R → J
  provable : ∀ r, Nonempty (Derivation base rule (goal r))

namespace Calculus
variable {R J : Type*} (C : Calculus R J)

abbrev ProofAt (r : R) := Derivation C.base C.rule (C.goal r)

private theorem sizesExist (r : R) : ∃ n, ∃ p : C.ProofAt r, p.size = n := by
  obtain ⟨p⟩ := C.provable r
  exact ⟨_,p,rfl⟩

noncomputable def leastSize (r : R) : ℕ := Nat.find (C.sizesExist r)

structure Translator (edge : R → R → ℕ → Prop) where
  translate : ∀ {a b n}, edge a b n → C.ProofAt b → C.ProofAt a
  overhead : ∀ {a b n} (e : edge a b n) (p : C.ProofAt b), (translate e p).size ≤ p.size+n

variable {edge : R → R → ℕ → Prop} (tr : C.Translator edge)

include tr in
theorem E2_edge {a b c} (e : edge a b c) : C.leastSize a ≤ C.leastSize b + c := by
  obtain ⟨p,hp⟩ := Nat.find_spec (C.sizesExist b)
  calc
    _ ≤ (tr.translate e p).size := Nat.find_min' (C.sizesExist a) ⟨_,rfl⟩
    _ ≤ p.size+c := tr.overhead e p
    _ = _ := congrArg (· + c) hp

include tr in
theorem E2_path {a b n} (p : Walk edge a b n) : C.leastSize a ≤ C.leastSize b + n := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    have h := C.E2_edge tr e
    omega

include tr in
theorem E2_distance (a b : R) : (C.leastSize a : WithTop ℕ) ≤
    ↑(C.leastSize b) + distance edge a b := by
  classical
  by_cases h : ∃ n, Walk edge a b n
  · rw [(E1_min h).1, ← Nat.cast_add]
    exact_mod_cast C.E2_path tr (E1_min h).2
  · simp [distance,h]

end Calculus

theorem E3_fingerprint {X Y I : Type*} {V : I → Type*} (f : X → Y)
    (p : (i : I) → X → V i) (q : (i : I) → Y → V i)
    (h : ∀ i x, q i (f x) = p i x) (x : X) : (fun i => q i (f x)) = fun i => p i x :=
  funext fun i => h i x

theorem E3_triangle {I X : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (d : I → X → X → ℝ) (tri : ∀ i a b c, d i a c ≤ d i a b + d i b c) (a b c : X) :
    ∑ i, w i * d i a c ≤ (∑ i, w i * d i a b) + ∑ i, w i * d i b c := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (tri ..) (hw i)

end Invariant
