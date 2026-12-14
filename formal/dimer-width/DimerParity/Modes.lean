import DimerParity.Column
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
The two choices b and b⁻¹ for one frequency give operators that send the
empty walk to the same new walk multiplied by bⁿ or b⁻ⁿ. Distinct eigenvalues
and the two identical layer entries let us repeat this without killing the seed.
-/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace DimerStrip.Parity

variable {K : Type} [Field K] {w : ℕ} [NeZero w]

def adjL : Module.End K (Site w → K) where
  toFun := adj
  map_add' u v := by
    funext x
    simp only [adj, Finset.sum_apply, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [Wire.act, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    funext x
    simp only [adj, Finset.sum_apply, Pi.smul_apply, RingHom.id_apply, smul_sum]
    apply sum_congr rfl
    intro e _
    simp only [Wire.act, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

theorem separate (u : K → Site w → K) (s : Finset K) {a : K}
    (ha : a ∉ s) (hna : u a ≠ 0) (he : ∀ t ∈ insert a s, adj (u t) = t • u t) :
    ∃ f : (Site w → K) →ₗ[K] K, f (u a) ≠ 0 ∧ ∀ t ∈ s, f (u t) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hna
    exact ⟨LinearMap.proj x, hx, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨hab,has⟩ := not_or.mp (mt mem_insert.mpr ha)
    obtain ⟨f,hf,hz⟩ := ih has (by intro t ht; exact he t (by simp at ht ⊢; tauto))
    let g := f.comp (adjL - b • (1 : Module.End K (Site w → K)))
    have hg (t) (ht : t ∈ insert a (insert b s)) : g (u t) = (t-b) * f (u t) := by
      change f (adj (u t) - b • u t) = _
      rw [he t ht, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_mul]
    refine ⟨g, by rw [hg a (by simp)]; exact mul_ne_zero (sub_ne_zero.mpr hab) hf, ?_⟩
    intro t ht
    rw [hg t (mem_insert_of_mem ht)]
    rcases mem_insert.mp ht with rfl | h
    · simp
    · rw [hz _ h, mul_zero]

def dot (u v : Site w → K) := ∑ i, u i * v i

omit [NeZero w] in
theorem dual_dot (f : (Site w → K) →ₗ[K] K) :
    ∃ p : Site w → K, ∀ v, dot p v = f v := by
  refine ⟨fun i => f (Pi.single i 1), fun v => ?_⟩
  have h : ∑ i, v i • Pi.single i (1 : K) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = f (∑ i, v i • Pi.single i (1 : K)) := by simp [dot, map_sum, mul_comm]
    _ = _ := congrArg f h

def symmSite (u : Site w → K) : Prop := ∀ i, u (i,true) = u (i,false)

variable [CharP K 2]

omit [NeZero w] in
theorem pair_zero {u v : Site w → K} (hu : symmSite u) (hv : symmSite v) : dot u v = 0 := by
  simp [dot, Fintype.sum_prod_type, hu _ , hv _, CharTwo.add_self_eq_zero]

def choices (t : K) : Set K := {b | b ≠ 0 ∧ b + b⁻¹ = t}

def signs (s : Finset K) : Set K := ∏ t ∈ s, choices t

def twist (u : Site w → K) (b : K) : Op (Site w) K := create u + b⁻¹ • lower u

theorem twist_col {u : Site w → K} {b t : K} (hb : b ∈ choices t)
    (hu : adj u = t • u) :
    twist u b * col w K = b • (col w K * twist u b) := by
  obtain ⟨hn, rfl⟩ := hb
  have eq : create (adj u) = (b + b⁻¹) • create u := by
    rw [hu]; simp [create, smul_sum, smul_smul]
  rw [twist, add_mul, col_lower, eq, smul_mul_assoc, ← col_create]
  simp only [mul_add, mul_smul_comm, add_smul, smul_add, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hz (v : Op (Site w) K) : v + v = 0 := by
    apply LinearMap.ext; intro x; funext A; exact CharTwo.add_self_eq_zero _
  rw [add_assoc, add_assoc, hz, add_zero, add_comm]

def orbit (w : ℕ) [NeZero w] (v : State (Site w) K) (n : ℕ) := (col w K ^ n) v

theorem twist_orbit {u : Site w → K} {b t : K} (hb : b ∈ choices t)
    (hu : adj u = t • u) (v : State (Site w) K) (n : ℕ) :
    twist u b (orbit w v n) = b^n • orbit w (twist u b v) n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    change twist u b ((col w K ^ (n+1)) v) = _
    rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply, twist_col hb hu]
    change b • col w K (twist u b (orbit w v n)) = _
    rw [ih, map_smul, smul_smul, pow_succ']
    simp only [orbit, pow_succ', Module.End.mul_apply]

def mode (w : ℕ) [NeZero w] (t : K) : Prop :=
  ∃ u : Site w → K, symmSite u ∧ u ≠ 0 ∧ adj u = t • u

def Free (u : K → Site w → K) (s : Finset K) (v : State (Site w) K) : Prop :=
  ∀ p, (∀ t ∈ s, dot p (u t) = 0) → lower p v = 0

omit [NeZero w] in
theorem push {p x : Site w → K} (v : State (Site w) K) :
    lower p (create x v) = create x (lower p v) + dot p x • v := by
  rw [← Module.End.mul_apply, lower_create]
  rfl

theorem advance {u : K → Site w → K} {s : Finset K} {a : K}
    (ha : a ∉ s) (hna : u a ≠ 0) (he : ∀ t ∈ insert a s, adj (u t) = t • u t)
    {v : State (Site w) K} (hv : v ≠ 0) (hf : Free u s v) :
    create (u a) v ≠ 0 ∧ Free u (insert a s) (create (u a) v) := by
  constructor
  · obtain ⟨f,hn,hz⟩ := separate u s ha hna he
    obtain ⟨p,hp⟩ := dual_dot f
    intro h
    have eq := push (p := p) (x := u a) v
    rw [h, map_zero, hf p (by simp only [hp]; exact hz), map_zero, zero_add, hp] at eq
    exact (smul_ne_zero hn hv) eq.symm
  · intro p hp
    rw [push, hf p (fun t h => hp t (mem_insert_of_mem h)), hp a (by simp)]
    simp

theorem propagate (u : K → Site w → K) (s : Finset K)
    (hs : ∀ t ∈ s, symmSite (u t) ∧ u t ≠ 0 ∧ adj (u t) = t • u t) :
    ∃ v : State (Site w) K, v ≠ 0 ∧ Free u s v ∧ ∀ g ∈ signs s, ∃ P : Op (Site w) K,
      ∀ n : ℕ, P (orbit w empty n) = g^n • orbit w v n := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨empty, fun h => ?_, fun p _ => lower_empty p, ?_⟩
    · have := congrFun h ∅; simp [empty] at this
    · intro g hg
      have : g = 1 := by simpa [signs] using hg
      exact ⟨1, by simp [this]⟩
  | @insert a s ha ih =>
    obtain ⟨v,hv,hf,hp⟩ := ih (fun t ht => hs t (mem_insert_of_mem ht))
    obtain ⟨hu,hna,he⟩ := hs a (by simp)
    obtain ⟨hv',hf'⟩ := advance ha hna (fun t ht => (hs t ht).2.2) hv hf
    refine ⟨_,hv',hf',?_⟩
    intro g hg
    rw [signs, prod_insert ha] at hg
    obtain ⟨b,hb,c,hc,rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨P,hP⟩ := hp c hc
    have hz : lower (u a) v = 0 := hf _ fun t ht => pair_zero hu (hs t (mem_insert_of_mem ht)).1
    have htw : twist (u a) b v = create (u a) v := by simp [twist, hz]
    refine ⟨twist (u a) b * P, fun n => ?_⟩
    rw [Module.End.mul_apply, hP, map_smul, twist_orbit hb he, htw, smul_smul, mul_pow, mul_comm]

end DimerStrip.Parity
