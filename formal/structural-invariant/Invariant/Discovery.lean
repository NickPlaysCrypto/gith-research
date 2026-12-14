import Invariant.Search
import Invariant.Geometry
import Invariant.Complexity

namespace Invariant

theorem F3_first_min {R : Type*} (ok : R → Bool) (cost : R → ℕ) (estimate : R → ℝ)
    (xs : List R) (sorted : xs.Pairwise (fun a b => estimate a ≤ estimate b)) {s : R}
    (found : (search ok cost xs).1 = some s) : ∀ t ∈ xs, ok t = true → estimate s ≤ estimate t := by
  induction xs with
  | nil => simp [search] at found
  | cons a xs ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp sorted
    by_cases h : ok a = true
    · have eq : a = s := by simpa [search,h] using found
      subst s
      intro t ht _
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_rfl
      · exact ha t ht
    · have tailFound : (search ok cost xs).1 = some s := by simpa [search,h] using found
      intro t ht hok
      rcases List.mem_cons.mp ht with rfl|ht
      · exact (h hok).elim
      · exact ih hs tailFound t ht hok

theorem Calculus.E2_lipschitz {R J : Type*} (C : Calculus R J) {edge : R → R → ℕ → Prop}
    (tr : C.Translator edge) {a b : R} {n m : ℕ} {D : ℝ} (p : Walk edge a b n)
    (q : Walk edge b a m) (hn : (n : ℝ) ≤ D) (hm : (m : ℝ) ≤ D) :
    |(C.leastSize a : ℝ) - C.leastSize b| ≤ D := by
  have ab := C.E2_path tr p
  have ba := C.E2_path tr q
  obtain ab' : (C.leastSize a : ℝ) ≤ C.leastSize b + n := by exact_mod_cast ab
  obtain ba' : (C.leastSize b : ℝ) ≤ C.leastSize a + m := by exact_mod_cast ba
  apply abs_le.mpr
  constructor <;> linarith

/-- The successful candidates cover the domain. Earlier failures incur their actual charges.
The size estimate concerns minimum derivation size. The returned derivation can be larger. -/
theorem discovery {R J I : Type*} [PseudoMetricSpace R] [DecidableEq R] (C : Calculus R J)
    {edge : R → R → ℕ → Prop} (tr : C.Translator edge)
    (domain : Finset R) (hd : domain.Nonempty) (xs : List R)
    (attempt : (r : R) → Option (C.ProofAt r)) (estimate : R → ℝ) (cost : R → ℕ)
    (sorted : xs.Pairwise (fun a b => estimate a ≤ estimate b)) {K ε δ : ℝ} (hk : 0 ≤ K)
    (cover : ∀ r ∈ domain, ∃ s ∈ xs, (attempt s).isSome = true ∧ dist r s ≤ ε)
    (routes : ∀ r ∈ domain, ∀ s ∈ xs, (attempt s).isSome = true →
      ∃ n m, Walk edge s r n ∧ Walk edge r s m ∧
        (n : ℝ) ≤ K*dist r s ∧ (m : ℝ) ≤ K*dist r s)
    (err : ∀ s ∈ xs, (attempt s).isSome = true → |(C.leastSize s : ℝ)-estimate s| ≤ δ)
    {G B T setup check H baseline : ℕ} (hg : setup ≤ G) (ht : check ≤ T)
    (cap : ∀ s ∈ xs, cost s ≤ B) (budget : G+xs.length*B+T < H) (lower : H ≤ baseline)
    {Q : Prop} {P : I → Prop} (toCore : ∀ s, C.ProofAt s → Q) (cert : ∀ i, Q → P i) :
    ∃ r ∈ domain, (∀ x ∈ domain, C.leastSize r ≤ C.leastSize x) ∧
      ∃ s ∈ xs, ∃ p : C.ProofAt s, attempt s = some p ∧
        (search (fun t => (attempt t).isSome) cost xs).1 = some s ∧
        (C.leastSize s : ℝ) ≤ C.leastSize r + K*ε + 2*δ ∧
        setup + (search (fun t => (attempt t).isSome) cost xs).2 + check < baseline ∧ ∀ i, P i := by
  classical
  let ok := fun t => (attempt t).isSome
  let net := xs.toFinset.filter fun s => ok s = true
  have mem (s) : s ∈ net ↔ s ∈ xs ∧ ok s = true := by simp [net]
  have hc : ∀ r ∈ domain, ∃ s ∈ net, dist r s ≤ ε := by
    intro r hr
    obtain ⟨s,hs,hit,near⟩ := cover r hr
    exact ⟨s,(mem s).2 ⟨hs,hit⟩,near⟩
  have lip : ∀ r ∈ domain, ∀ s ∈ net, |(C.leastSize s : ℝ)-C.leastSize r| ≤ K*dist r s := by
    intro r hr s hs
    obtain ⟨hxs,hit⟩ := (mem s).1 hs
    obtain ⟨n,m,p,q,hn,hm⟩ := routes r hr s hxs hit
    exact C.E2_lipschitz tr p q hn hm
  obtain ⟨r,hr,hmin,t,htnet,_,htsize⟩ := F1_cover hd hk hc lip
  obtain ⟨htxs,hit⟩ := (mem t).1 htnet
  obtain ⟨s,hs,hok,found,work⟩ := F3_search ok cost xs B cap ⟨t,htxs,hit⟩
  have first := F3_first_min ok cost estimate xs sorted found
  -- Apply the calibrated estimate bound to the actual selected minimizer, including ties.
  have hselected := (abs_le.mp (err s hs hok)).2
  have hbest := (abs_le.mp (err t htxs hit)).1
  have rank := first t htxs hit
  have hsBound : (C.leastSize s : ℝ) ≤ C.leastSize r + K*ε + 2*δ := by linarith
  obtain ⟨p,hp⟩ : ∃ p, attempt s = some p := by
    cases result : attempt s with
    | none => simp [ok,result] at hok
    | some p => exact ⟨p,rfl⟩
  exact ⟨r,hr,fun x hx => by exact_mod_cast hmin x hx,s,hs,p,hp,found,hsBound,
    by change setup + (search ok cost xs).2 + check < baseline; omega,G3_common cert (toCore s p)⟩

end Invariant
