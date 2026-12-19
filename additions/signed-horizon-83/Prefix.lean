import Window

namespace Window

def geo (k : ℕ) (s : ℤ) : ℕ → ℤ
  | 0 => 0
  | d+1 => geo k s d + if k ∣ d then base^d * s^(d/k) else 0

def geomRows (lo : ℕ) : List ℕ → List Rows
  | [] => [[]]
  | k::l => (geomRows lo l).flatMap fun ps =>
     [(k,geo k 1 lo)::ps, (k,geo k (-1) lo)::ps]

def cover (roots : List Rows) (ps : Rows) (p : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, _, f => decide (((1,f)::ps) ∈ roots)
  | n+1, b, f =>
    let test := fun g =>
      decide (3*b.natAbs < 2 * ModCut.dist (base*b).natAbs p.natAbs g) ||
        cover roots ps p n (base*b) g
    test (f+b) && test (f-b)

def allCovered (roots : List Rows) (m : ℕ) (ks : List ℕ) :=
  (geomRows (m+1) ks).all fun ps => cover roots ps (product ps % base^(m+1)) m base 1

end Window
