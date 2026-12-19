import H1Methods.Search.ModCut

namespace Window
abbrev Rows := List (ℕ × ℤ)
def base : ℤ := 1073741824
def product (rows : Rows) : ℤ := (rows.map Prod.snd).prod

def newTerms (lo len k : ℕ) : List ℤ :=
  ((List.range' lo len).filter (fun i => decide (k ∣ i))).map (fun i => base ^ i)

def inputs (lo len : ℕ) (pre : ℤ) : Rows → List ℤ
  | [] => []
  | (k,p)::ps => (newTerms lo len k).map (fun c => c * (pre * product ps)) ++
      inputs lo len (pre*p) ps

def outputs (oddDegrees : List ℕ) := oddDegrees.map (fun i => base ^ i)

def valid (lo len : ℕ) (oddDegrees : List ℕ) (rows : Rows) (t : ModCut.Tree) : Bool :=
  ModCut.check (base^(lo+len)) (2*base^(lo-1)) t (product rows)
    (inputs lo len 1 rows ++ outputs oddDegrees)

end Window
