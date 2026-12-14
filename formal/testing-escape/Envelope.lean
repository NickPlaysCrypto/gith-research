import Spectrum
open Finset
namespace GroupCutoff.Strategy.Global

/-- r positive triples and f free sites. -/
def scanMass (r f d : ℕ) := sieve d (3*r+f) (List.replicate r 3)

theorem mass_next (r f d : ℕ) :
    scanMass (r+1) f d = scanMass r (f+3) d - scanMass r f d := by
  unfold scanMass
  rw [List.replicate_succ,sieve,show 3*(r+1)+f-3=3*r+f by omega,
    show 3*(r+1)+f=3*r+(f+3) by omega]

theorem mass_zero (r f : ℕ) : scanMass (r+1) f 0 = 0 := by
  induction r generalizing f with
  | zero => rw [mass_next]; simp [scanMass,sieve]
  | succ r ih => rw [mass_next,ih,ih,Nat.sub_self]

theorem mass_pascal (r f d : ℕ) :
    scanMass r (f+1) (d+1) = scanMass r f d + scanMass r f (d+1) := by
  induction r generalizing f d with
  | zero => simp [scanMass,sieve,Nat.choose_succ_succ]
  | succ r ih =>
    have growth (k : ℕ) : scanMass r f k ≤ scanMass r (f+3) k := by
      cases k with
      | zero =>
        cases r with
        | zero => simp [scanMass,sieve]
        | succ r => rw [mass_zero,mass_zero]
      | succ k =>
        have a := ih f k
        have b := ih (f+1) k
        have c := ih (f+2) k
        simp only [Nat.add_assoc,show (1:ℕ)+1=2 by decide,show (2:ℕ)+1=3 by decide] at b c
        omega
    rw [mass_next,mass_next,mass_next,show f+1+3=f+3+1 by omega,ih,ih f d]
    have := growth d
    have := growth (d+1)
    omega

theorem mass_rec (r f d : ℕ) :
    scanMass (r+1) f (d+3) =
      3*scanMass r f (d+2) + 3*scanMass r f (d+1) + scanMass r f d := by
  rw [mass_next]
  have := mass_pascal r (f+2) (d+2)
  have := mass_pascal r (f+1) (d+2)
  have := mass_pascal r (f+1) (d+1)
  have := mass_pascal r f (d+2)
  have := mass_pascal r f (d+1)
  have := mass_pascal r f d
  simp only [Nat.add_assoc,show (1:ℕ)+1=2 by decide,show (2:ℕ)+1=3 by decide] at *
  omega

theorem mass_small (r f d : ℕ) (lt : d < r) : scanMass r f d = 0 := by
  induction r generalizing f d with
  | zero => omega
  | succ r ih =>
    cases d with
    | zero => exact mass_zero _ _
    | succ d =>
      have low (u : ℕ) : scanMass r (u+1) (d+1) = scanMass r u (d+1) := by
        rw [mass_pascal,ih u d (by omega),zero_add]
      rw [mass_next,show f+3 = (f+1+1)+1 by omega,low,low,low,Nat.sub_self]

/-- A three-point base case suffices since 3/4 + 3/16 + 1/64 < 1. -/
theorem mass_bound {b k : ℕ} (start : 3 ≤ b)
    (base : ∀ j : Fin 3, ∀ i : Fin (b+3), k*scanMass i.val 2 (b+j.val) ≤ 4^(b+j.val))
    (r d : ℕ) (lo : b ≤ d) : k*scanMass r 2 d ≤ 4^d := by
  induction r generalizing d with
  | zero =>
    have : scanMass 0 2 d = 0 := by
      simpa [scanMass,sieve] using Nat.choose_eq_zero_of_lt (show 2 < d by omega)
    simp [this]
  | succ r ih =>
    by_cases le : d < r+1
    · rw [mass_small _ _ _ le]; simp
    by_cases low : d < b+3
    · have ans := base ⟨d-b,by omega⟩ ⟨r+1,by omega⟩
      dsimp only at ans
      rwa [show b+(d-b)=d by omega] at ans
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d by omega)
    rw [add_comm] at eq
    subst d
    have z := ih m (by omega)
    have y := ih (m+1) (by omega)
    have x := ih (m+2) (by omega)
    rw [mass_rec,mul_add,mul_add,mul_left_comm k 3,mul_left_comm k 3]
    rw [pow_succ] at y
    rw [pow_succ,pow_succ] at x
    rw [pow_succ,pow_succ,pow_succ]
    omega

theorem scan_five (r d : ℕ) (lo : 5 ≤ d) : 2*scanMass r 2 d ≤ 4^d :=
  mass_bound (b := 5) (by decide) (by decide +kernel) r d lo

theorem scan_twelve (r d : ℕ) (lo : 12 ≤ d) : 4*scanMass r 2 d ≤ 4^d :=
  mass_bound (b := 12) (by decide) (by decide +kernel) r d lo

theorem terminal_count {n r d : ℕ} {V : Items n} {ps : List (Items n)}
    (sep : ps.Pairwise Disjoint) (size : V.card = 3*r+2)
    (shape : sizesAt V ps = List.replicate r 3) (lo : 5 ≤ d) :
    (family V d ps).card ≤ 2^(2*d-1) := by
  rw [(sieve_card sep V d).1,size,shape]
  have b := scan_five r d lo
  rw [show 4^d = 2^(2*d-1)*2 by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_succ,show 2*d-1+1=2*d by omega]] at b
  change scanMass r 2 d ≤ _
  omega

end GroupCutoff.Strategy.Global
