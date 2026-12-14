import Mathlib

namespace Invariant
section Net
variable {R : Type*} [PseudoMetricSpace R] {domain net : Finset R} {V estimate : R → ℝ}
variable {K ε δ : ℝ}

theorem F1_cover (hd : domain.Nonempty) (hk : 0 ≤ K)
    (cover : ∀ r ∈ domain, ∃ s ∈ net, dist r s ≤ ε)
    (lip : ∀ r ∈ domain, ∀ s ∈ net, |V s - V r| ≤ K * dist r s) :
    ∃ r ∈ domain, (∀ x ∈ domain, V r ≤ V x) ∧
      ∃ s ∈ net, (∀ x ∈ net, V s ≤ V x) ∧ V s ≤ V r + K*ε := by
  obtain ⟨r,hr,hmin⟩ := domain.exists_min_image V hd
  obtain ⟨t,ht,htd⟩ := cover r hr
  obtain ⟨s,hs,hbest⟩ := net.exists_min_image V ⟨t,ht⟩
  have h := (abs_le.mp (lip r hr t ht)).2
  have := mul_le_mul_of_nonneg_left htd hk
  exact ⟨r,hr,hmin,s,hs,hbest,by linarith [hbest t ht]⟩

theorem F2_noisy (hd : domain.Nonempty) (hk : 0 ≤ K)
    (cover : ∀ r ∈ domain, ∃ s ∈ net, dist r s ≤ ε)
    (lip : ∀ r ∈ domain, ∀ s ∈ net, |V s - V r| ≤ K * dist r s)
    (err : ∀ s ∈ net, |V s - estimate s| ≤ δ) :
    ∃ r ∈ domain, (∀ x ∈ domain, V r ≤ V x) ∧ ∃ s ∈ net,
      (∀ x ∈ net, estimate s ≤ estimate x) ∧ V s ≤ V r + K*ε+2*δ := by
  obtain ⟨r,hr,hm,t,ht,_,hb⟩ := F1_cover hd hk cover lip
  obtain ⟨s,hs,hsmin⟩ := net.exists_min_image estimate ⟨t,ht⟩
  obtain ⟨_,hu⟩ := abs_le.mp (err s hs)
  obtain ⟨hl,_⟩ := abs_le.mp (err t ht)
  exact ⟨r,hr,hm,s,hs,hsmin,by linarith [hsmin t ht]⟩
end Net

/-- Charge every attempted candidate, including the successful one. -/
def search {R : Type*} (ok : R → Bool) (cost : R → ℕ) : List R → Option R × ℕ
  | [] => (none,0)
  | x::xs => if ok x then (some x,cost x) else
      let (answer,work) := search ok cost xs
      (answer,cost x + work)

theorem F3_search {R : Type*} (ok : R → Bool) (cost : R → ℕ) (xs : List R) (B : ℕ)
    (cap : ∀ x ∈ xs, cost x ≤ B) (hit : ∃ x ∈ xs, ok x = true) :
    ∃ x ∈ xs, ok x = true ∧ (search ok cost xs).1 = some x ∧
      (search ok cost xs).2 ≤ xs.length * B := by
  induction xs with
  | nil => simp at hit
  | cons a xs ih =>
    have ha := cap a (by simp)
    by_cases h : ok a = true
    · refine ⟨a,by simp,h,by simp [search,h],?_⟩
      simp [search,h,Nat.succ_mul]
      omega
    · obtain ⟨x,hx,hv⟩ := hit
      have hx' : x ∈ xs := by rcases List.mem_cons.mp hx with rfl|hm; exact False.elim (h hv); exact hm
      obtain ⟨t,ht,hok,hres,hwork⟩ := ih (fun z hz => cap z (List.mem_cons_of_mem _ hz)) ⟨x,hx',hv⟩
      exact ⟨t,List.mem_cons_of_mem _ ht,hok,by simpa [search,h] using hres,
        by simpa [search,h,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add ha hwork⟩

theorem F3_budget {R : Type*} (ok : R → Bool) (cost : R → ℕ) (xs : List R)
    {B G T overhead check : ℕ} (hg : overhead ≤ G) (ht : check ≤ T)
    (cap : ∀ x ∈ xs, cost x ≤ B) (hit : ∃ x ∈ xs, ok x = true) :
    overhead + (search ok cost xs).2 + check ≤ G + xs.length * B + T := by
  obtain ⟨_,_,_,_,h⟩ := F3_search ok cost xs B cap hit
  omega

end Invariant
