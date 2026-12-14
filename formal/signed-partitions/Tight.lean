import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring
namespace Partition
abbrev Rows := List (ℕ × ℤ)

def prodVal (v : Rows) := (v.map Prod.snd).prod

def extend (d : ℕ) (b : ℤ) : Rows → List Rows
 | [] => [[]]
 | (k,t) :: l =>
    let r := extend d b l
    if k ∣ d then r.flatMap fun u => [(k,t+b)::u,(k,t-b)::u]
    else r.map fun u => (k,t)::u

def near (b v : ℤ) : Bool :=
  let r := v % (512*b)
  decide (2*r < 3*b) || decide (1021*b < 2*r)

def late : ℕ → ℕ → ℤ → Rows → Bool
 | 0, _, _, _ => false
 | n+1, d, b, v => (extend d b v).all fun w =>
    !near b (prodVal w) || late n (d+1) (512*b) w

def early (v : Rows) (p : ℤ) : ℕ → ℤ → ℤ → Bool
 | 0, b, f => late 17 57 b ((1,f)::v)
 | n+1, b, f =>
    (!near b ((f+b)*p) || early v p n (512*b) (f+b)) &&
    (!near b ((f-b)*p) || early v p n (512*b) (f-b))

def geo (k : ℕ) (s : ℤ) : ℕ → ℤ
 | 0 => 0
 | i+1 => geo k s i + 512^i * (if k ∣ i then s^(i/k) else 0)

def blocks : List ℕ → List Rows
 | [] => [[]]
 | k::l => (blocks l).flatMap fun w => [(k,geo k 1 57)::w,(k,geo k (-1) 57)::w]

def test (w : Rows) := early w (prodVal w) 56 512 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem done : (blocks [2,3,4,5,6,7,8,9]).all test = true := by decide +kernel
end Partition
