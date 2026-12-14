import Mathlib.NumberTheory.PowModTotient

namespace ProductProof

inductive Tree where
  | tip (b : ℕ)
  | fork (l r : Tree)

open ProductProof.Tree

def value : Tree → ℕ
  | tip b => b
  | fork l r => value l * value r

def height : Tree → ℕ
  | tip _ => 0
  | fork l r => 1 + max (height l) (height r)

-- The more general hypothesis allows large leaves. None is a multiple of n.
def Avoid (n : ℕ) : Tree → Prop
  | tip b => ¬n ∣ b
  | fork l r => Avoid n l ∧ Avoid n r

def Below (n : ℕ) : Tree → Prop
  | tip b => 0 < b ∧ b < n
  | fork l r => Below n l ∧ Below n r

theorem avoid_of_below {n : ℕ} {t : Tree} (h : Below n t) : Avoid n t := by
  induction t with
  | tip b =>
    rw [Below] at h
    exact fun d => (Nat.not_le_of_lt h.2) (Nat.le_of_dvd h.1 d)
  | fork l r il ir =>
    rw [Below] at h
    exact ⟨il h.1,ir h.2⟩

-- Count only gcd queries. Computing subtree products is additional work.
def descend (n : ℕ) : ℕ → Tree → ℕ
  | 0, _ => 1
  | _+1, tip _ => 1
  | k+1, fork l r =>
      let d := Nat.gcd n (value l)
      if d = 1 then descend n k r else
        if d = n then descend n k l else d

def Proper (n d : ℕ) : Prop := 1 < d ∧ d < n ∧ d ∣ n

theorem extract {n : ℕ} (hn : 1 < n) (t : Tree) (k : ℕ)
    (hk : height t ≤ k) (ha : Avoid n t) (h : n ∣ value t) :
    Proper n (descend n k t) := by
  induction t generalizing k with
  | tip b => exact (ha h).elim
  | fork l r il ir =>
    rw [height] at hk
    rw [value] at h
    rw [Avoid] at ha
    cases k with
    | zero => omega
    | succ k =>
      rw [descend]
      split
      · rename_i hc
        exact ir k (by omega) ha.2 ((Nat.coprime_iff_gcd_eq_one.mpr hc).dvd_of_dvd_mul_left h)
      · rename_i ne
        split
        · rename_i eq
          exact il k (by omega) ha.1 (Nat.gcd_eq_left_iff_dvd.mp eq)
        · rename_i ne'
          have pos := Nat.gcd_pos_of_pos_left (value l) (show 0 < n by omega)
          have dv := Nat.gcd_dvd_left n (value l)
          have le := Nat.le_of_dvd (by omega : 0 < n) dv
          exact ⟨by omega,by omega,dv⟩

theorem composite {n : ℕ} (hn : 1 < n) (t : Tree)
    (h : n ∣ value t) (small : Below n t) : ¬ Nat.Prime n := by
  obtain ⟨lo,hi,dv⟩ := extract hn t _ (le_refl _) (avoid_of_below small) h
  intro p
  exact (Nat.dvd_prime p).mp dv |>.elim (by omega) (by omega)

theorem collective (targets : List ℕ) (t : Tree)
    (cover : targets.prod ∣ value t)
    (small : ∀ n ∈ targets, 1 < n ∧ Below n t) :
    ∀ n ∈ targets, Proper n (descend n (height t) t) := by
  intro n mem
  have h := small n mem
  exact extract h.1 t _ (le_refl _) (avoid_of_below h.2)
    (dvd_trans (List.dvd_prod mem) cover)

example : descend 35 2 (fork (tip 9) (fork (tip 10) (tip 14))) = 5 := by decide +kernel
example : descend 36 2 (fork (tip 9) (fork (tip 10) (tip 14))) = 9 := by decide +kernel
#print axioms extract
#print axioms collective
#print axioms composite
end ProductProof
