import Singleton
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
open Finset
namespace GroupCutoff.Strategy.Global

theorem weighted_choose (a b : ℕ) (le : b ≤ a) : 2^(a-b) * a.choose b ≤ 3^a := by
  rw [show 3 = (1:ℕ)+2 by decide,add_pow]
  have w := single_le_sum (f := fun i => (1:ℕ)^i * 2^(a-i) * (a.choose i : ℕ))
    (fun i _ => Nat.zero_le _) (mem_range.mpr (show b < a+1 by omega))
  simpa using w

theorem rate_weakening {A B m k : ℕ} (mk : m ≤ k) (e : A * 3^m < 4^m * B) :
    A * 3^k < 4^k * B := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le mk
  rw [pow_add,pow_add,← mul_assoc,mul_right_comm (4^m)]
  exact (Nat.mul_lt_mul_of_pos_right e (show 0 < 3^r by positivity)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r))

theorem rate {n h k d : ℕ} {F : Finset (Items n)} (layer : ∀ X ∈ F, X.card = d)
    (proof : Deny F h k) : 2^(h+(n-d)) * 3^k < 4^k * 3^n := by
  have cut : slice F univ ∅ d :=
    fun X hx => ⟨empty_subset _,subset_univ _,layer X hx⟩
  obtain ⟨m,r,u,mk,_,rd,du,un,pay,gt⟩ := singleton_bound proof cut
  rw [card_empty,card_fin] at pay
  rw [card_fin] at un
  let z := n-m-(u-r)
  have eq : m+r+(n-d) = m+m+z+((u-r)-(d-r)) := by unfold z; omega
  have tot : z+(u-r)+m = n := by unfold z; omega
  apply rate_weakening mk
  rw [pow_add]
  apply (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right gt (show 0 < (2:ℕ)^(n-d) by positivity)) (show 0 < (3:ℕ)^m by positivity)).trans_le
  calc
    _ = 2^(m+r+(n-d)) * (u-r).choose (d-r) * 3^m := by rw [pow_add];ring
    _ = 4^m * (2^z * (2^((u-r)-(d-r)) * (u-r).choose (d-r)) * 3^m) := by
      rw [eq,pow_add,pow_add,pow_add,show (4:ℕ)=2*2 by decide,mul_pow];ring
    _ ≤ 4^m * (3^z * 3^(u-r) * 3^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide) _) (weighted_choose _ _ (by omega))))
    _ = _ := by rw [← pow_add,← pow_add,tot]

theorem thousand {B : Items 3002} {k : ℕ}
    (proof : Deny (family univ 1000 [B]) 2998 k) : 583 ≤ k := by
  have u := rate (d := 1000) (fun X hx => ((family_iff ..).mp hx).2.1) proof
  by_contra! low
  have z := rate_weakening (show k ≤ 582 by omega) u
  exact (by decide +kernel : ¬ (2:ℕ)^(2998+(3002-1000)) * 3^582 < 4^582 * 3^3002) z

end GroupCutoff.Strategy.Global
