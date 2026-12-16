import Std

/-!
Propagation for a quadratic character of a rank-one elliptic net.
The inputs are the character identities, not an axiomatization of an elliptic curve.
* regular comes from x(P)-x((n+1)P) being a nonzero square.
* before and atZero are the two surviving terms of Ward's m=2 identity,
  when -1 is square and c 1 = c 2 = 1.
No division at a vanishing value. No oracle for a period of the character.
-/
namespace Ward

theorem separated {r n k : Nat} (hr : 4 ≤ r) (hk : 0 < k) (hs : k ≤ 3)
    (h : r ∣ n + k) : ¬ r ∣ n := by
  intro hn
  have : r ∣ k := (Nat.dvd_add_right hn).mp h
  have := Nat.le_of_dvd hk this
  omega

theorem propagate (c : Nat → Int) (r : Nat) (hr : 4 ≤ r)
    (zeros : ∀ n, c n = 0 ↔ r ∣ n)
    (one : c 1 = 1) (two : c 2 = 1)
    (regular : ∀ n, c n ≠ 0 → c (n+1) ≠ 0 → c (n+2) ≠ 0 →
      c (n+2) * c n = 1)
    (before : ∀ n, c (n+3) = 0 → c (n+4) * c n = c 3 * c (n+2)^2)
    (atZero : ∀ n, c (n+2) = 0 → c (n+4) * c n = c (n+3) * c (n+1)) :
    ∀ t, c t ≠ 0 → c t = 1 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    match t with
    | 0 => exact (ht ((zeros 0).mpr (Nat.dvd_zero r))).elim
    | 1 => exact one
    | 2 => exact two
    | 3 => simpa [one] using regular 1 (by omega) (by exact two ▸ Int.one_ne_zero) ht
    | n + 4 =>
      by_cases a : c (n+3) = 0
      · have d := (zeros _).mp a
        have c0 : c n ≠ 0 := mt (zeros _).mp (separated hr (by decide : 0 < 3) (by decide) d)
        have c2 : c (n+2) ≠ 0 := mt (zeros _).mp
          (separated hr (by decide : 0 < 1) (by decide) d)
        have c3 : c 3 ≠ 0 := by
          intro h
          have := Nat.le_of_dvd (by decide : 0 < 3) ((zeros 3).mp h)
          omega
        simpa [ih n (by omega) c0, ih (n+2) (by omega) c2, ih 3 (by omega) c3]
          using before n a
      by_cases b : c (n+2) = 0
      · have d := (zeros _).mp b
        have c0 : c n ≠ 0 := mt (zeros _).mp (separated hr (by decide : 0 < 2) (by decide) d)
        have c1 : c (n+1) ≠ 0 := mt (zeros _).mp
          (separated hr (by decide : 0 < 1) (by decide) d)
        simpa [ih n (by omega) c0, ih (n+1) (by omega) c1, ih (n+3) (by omega) a]
          using atZero n b
      simpa [ih (n+2) (by omega) b] using regular (n+2) b a ht

end Ward
