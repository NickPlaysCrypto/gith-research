import Std

/- Cost test only. The power-series implication is a separate proof obligation. -/
namespace Cover
def modulus : Nat := 512 ^ 70

-- 'carry' represents the difference of the partial free row and the
-- denominator times the partial output, after dropping processed digits.
def reject (r q : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, d, carry =>
    let step := fun u : Nat =>
      let digit := u % 512
      if digit == 0 then reject r q fuel (d+1) (u / 512)
      else if digit == 1 then reject r q fuel (d+1) ((u + modulus - q) / 512)
      else if digit == 511 then reject r q fuel (d+1) ((u + q) / 512)
      else true
    if d % r == 0 then step (carry+1) && step (carry+modulus-1) else step carry

-- The free row has no denominator factor. All other rows get both signs.
def signs (h r : Nat) : List Nat → Nat → Bool
  | [], q => reject r q h 1 ((modulus+1-q)/512)
  | k::ks, q =>
    if k == r then signs h r ks q
    else signs h r ks (q * (modulus+1-512^k) % modulus) &&
         signs h r ks (q * (1+512^k) % modulus)

def rows : List Nat := [1,2,3,4,5,6,7,8,9]
def emptyAt (h : Nat) : Bool := rows.all (fun r => signs h r rows 1)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exhausted : emptyAt 69 = true := by decide +kernel
theorem survivor : emptyAt 68 = false := by decide +kernel
end Cover
