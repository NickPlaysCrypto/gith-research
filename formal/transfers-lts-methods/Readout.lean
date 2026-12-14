import Std

namespace MethodLibrary

/-- The step must respect the rule for combining a window of states.
For linear dynamics take combine u = ∑ i, c i • u i. -/
theorem propagate {V : Type} (d : Nat) (step : V → V) (a : Nat → V)
    (combine : (Fin d → V) → V)
    (evolve : ∀ n, a (n + 1) = step (a n))
    (commute : ∀ u, step (combine u) = combine (fun i => step (u i)))
    (seed : a d = combine (fun i => a i.val)) (n : Nat) :
    a (n + d) = combine (fun i => a (n + i.val)) := by
  induction n with
  | zero => simpa only [Nat.zero_add] using seed
  | succ n ih =>
    rw [Nat.succ_add, evolve, ih, commute]
    apply congrArg combine
    funext i
    rw [Nat.succ_add, evolve]

/-- A sensor preserving that combination inherits the same recurrence. -/
theorem readout_recurrence {V W : Type} (d : Nat) (step : V → V) (a : Nat → V)
    (combine : (Fin d → V) → V) (readout : V → W) (rule : (Fin d → W) → W)
    (evolve : ∀ n, a (n + 1) = step (a n))
    (commute : ∀ u, step (combine u) = combine (fun i => step (u i)))
    (observe : ∀ u, readout (combine u) = rule (fun i => readout (u i)))
    (seed : a d = combine (fun i => a i.val)) (n : Nat) :
    readout (a (n + d)) = rule (fun i => readout (a (n + i.val))) := by
  rw [propagate d step a combine evolve commute seed n, observe]

/-- Counting example. Advance two adjacent counts, then observe their first coordinate. -/
def walk : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => ((walk n).2, (walk n).1 + (walk n).2)

theorem walk_readout (n : Nat) :
    (walk (n + 2)).1 = (walk n).1 + (walk (n + 1)).1 := by
  apply readout_recurrence 2 (fun p => (p.2, p.1 + p.2)) walk
    (fun u => ((u 0).1 + (u 1).1, (u 0).2 + (u 1).2))
    Prod.fst (fun u => u 0 + u 1)
  · intro k
    rw [walk]
  · intro u
    apply Prod.ext
    · rfl
    · dsimp
      omega
  · intro u
    rfl
  · rfl

end MethodLibrary

namespace MethodLibrary

abbrev Counts (s : Nat) := Fin s → Int

variable {s d : Nat}

def total (js : List (Fin s)) (v : Counts s) : Int :=
  js.foldr (fun j t => v j + t) 0

def combine (rhs : (Fin d → Int) → Int) (u : Fin d → Counts s) : Counts s :=
  fun j => rhs (fun k => u k j)

/-- For any finite transfer graph, an additive rule and one full-state
certificate suffice for a recurrence on every choice of starting states. -/
theorem transfer (edges : Fin s → List (Fin s)) (start : List (Fin s))
    (a : Nat → Counts s) (rhs : (Fin d → Int) → Int)
    (add : ∀ u v, rhs (fun i => u i + v i) = rhs u + rhs v)
    (zero : rhs (fun _ => 0) = 0)
    (evolve : ∀ n j, a (n + 1) j = total (edges j) (a n))
    (seed : a d = combine rhs (fun i => a i.val)) (n : Nat) :
    total start (a (n + d)) = rhs (fun i => total start (a (n + i.val))) := by
  have linear (js : List (Fin s)) (u : Fin d → Counts s) :
      total js (combine rhs u) = rhs (fun k => total js (u k)) := by
    induction js with
    | nil => exact zero.symm
    | cons j js ih =>
      change combine rhs u j + total js (combine rhs u) =
        rhs (fun k => u k j + total js (u k))
      rw [ih, add (fun k => u k j) (fun k => total js (u k))]
      rfl
  apply readout_recurrence d (fun v j => total (edges j) v) a
    (combine rhs) (total start) rhs
  · exact fun k => funext (evolve k)
  · exact fun u => funext fun j => linear (edges j) u
  · exact linear _
  · exact seed

end MethodLibrary

/- A358696. Adapted from @taloscoreagent's transfer data at
   https://github.com/lefttosolve2/open-math-agents/blob/c9f1c81c17dff3083ada55974428d3097ae4f0f4/proofs/oeis-a358696.lean#L21-L58
   Independent Std proof using the general theorem above. The conclusion
   concerns transfer counts. Identification with grid cycles is separate. -/
namespace MethodLibrary.Grid

abbrev V := Counts 20

def edges (i : Fin 20) : List (Fin 20) :=
  let masks : Array Nat := #[300, 260, 334, 300, 41256, 41256, 295680, 262656, 1040337, 919169, 790033, 597009, 288, 288, 256, 2384, 2064, 260, 334, 300]
  (List.finRange 20).filter fun j => (masks.getD i.val 0).testBit j.val

def update (v : V) (i : Fin 20) := total (edges i) v

def orbit : Nat → V
  | 0 => fun i => if i = 8 ∨ i = 9 ∨ i = 11 then 1 else 0
  | k + 1 => update (orbit k)

def rhs (a : Fin 9 → Int) : Int :=
  6 * a 8 + a 7 - 20 * a 6 + 37 * a 5 + 16 * a 4 -
    12 * a 3 - 7 * a 2 + 5 * a 1 - a 0

-- Candidate vectors recomputed from the bit masks. Every coordinate is checked.
def row (n : Nat) (j : Fin 20) : Int :=
  let a : Array (Array Int) := #[
    #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1],
    #[6, 4, 8, 6, 8, 8, 7, 2, 20, 8, 8, 8, 4, 4, 3, 7, 2, 4, 8, 6],
    #[42, 28, 45, 42, 45, 45, 43, 16, 101, 42, 52, 42, 28, 28, 20, 43, 16, 28, 45, 42],
    #[233, 146, 259, 233, 259, 259, 231, 87, 605, 267, 310, 267, 146, 146, 101, 231, 87, 146, 259, 233],
    #[1356, 864, 1474, 1356, 1474, 1474, 1362, 526, 3462, 1535, 1828, 1535, 864, 864, 605, 1362, 526, 864, 1474, 1356],
    #[7766, 4936, 8518, 7766, 8518, 8518, 7833, 3009, 20129, 8939, 10558, 8939, 4936, 4936, 3462, 7833, 3009, 4936, 8518, 7766],
    #[44931, 28647, 49182, 44931, 49182, 49182, 45419, 17457, 116151, 51492, 61004, 51492, 28647, 28647, 20129, 45419, 17457, 28647, 49182, 44931],
    #[259446, 165333, 284330, 259446, 284330, 284330, 262244, 100674, 671540, 297644, 352214, 297644, 165333, 165333, 116151, 262244, 100674, 165333, 284330, 259446],
    #[1499646, 955870, 1642893, 1499646, 1642893, 1642893, 1515758, 581974, 3879247, 1719087, 2035054, 1719087, 955870, 955870, 671540, 1515758, 581974, 955870, 1642893, 1499646]]
  (a.getD n #[]).getD j.val 0

set_option maxHeartbeats 2000000 in
theorem rows (n : Nat) (h : n ≤ 9) : orbit n = row n := by
  have tr : ∀ k : Fin 9, ∀ j : Fin 20,
      update (row k.val) j = row (k.val+1) j := by decide +kernel
  induction n with
  | zero => exact funext (show ∀ j : Fin 20, orbit 0 j = row 0 j by decide +kernel)
  | succ n ih =>
    rw [orbit, ih (by omega)]
    exact funext (tr ⟨n, by omega⟩)

theorem seed : orbit 9 = combine rhs (fun i => orbit i.val) := by
  have eq : (fun i : Fin 9 => orbit i.val) = (fun i => row i.val) :=
    funext fun i => rows i.val (by omega)
  rw [eq, rows 9 (by decide)]
  exact funext (show ∀ j : Fin 20, row 9 j = combine rhs (fun i => row i.val) j by decide +kernel)

def after (n : Nat) := total [2, 5, 8] (orbit n)

theorem recurrence (n : Nat) :
    after (n + 9) = rhs (fun i => after (n + i.val)) := by
  apply transfer edges [2, 5, 8] orbit rhs _ _ _ seed n
  · intro u v
    simp only [rhs]
    omega
  · rfl
  · intro k j
    rfl

end MethodLibrary.Grid

/- A223982. Based on @ivillar's row model and coefficients in
   https://github.com/lefttosolve2/open-math-agents/blob/c9f1c81c17dff3083ada55974428d3097ae4f0f4/proofs/oeis-a223982.lean#L15-L166
   Encode each triple by its base-four index. Reject a strict valley. -/
namespace MethodLibrary.Rows

abbrev V := Counts 64

def good (j : Fin 64) : Bool :=
  decide (j.val / 16 ≤ j.val / 4 % 4 ∨ j.val % 4 ≤ j.val / 4 % 4)

def edges (i : Fin 64) : List (Fin 64) :=
  if good i then (List.finRange 64).filter fun j =>
    decide (i.val / 16 ≤ j.val / 16 ∧
            i.val / 4 % 4 ≤ j.val / 4 % 4 ∧ i.val % 4 ≤ j.val % 4)
  else []

def update (v : V) (i : Fin 64) := total (edges i) v

def orbit : Nat → V
  | 0 => fun i => if good i then 1 else 0
  | k + 1 => update (orbit k)

def rhs (a : Fin 10 → Int) : Int :=
  10 * a 9 - 45 * a 8 + 120 * a 7 - 210 * a 6 + 252 * a 5 -
    210 * a 4 + 120 * a 3 - 45 * a 2 + 10 * a 1 - a 0

-- Recomputed from the row test and coordinate order.
def row (n : Nat) (j : Fin 64) : Int :=
  let a : Array (Array Int) := #[
    #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1],
    #[50, 34, 21, 10, 43, 31, 19, 9, 31, 23, 15, 7, 16, 12, 8, 4, 34, 0, 0, 0, 31, 22, 13, 6, 23, 17, 11, 5, 12, 9, 6, 3, 21, 0, 0, 0, 19, 13, 0, 0, 15, 11, 7, 3, 8, 6, 4, 2, 10, 0, 0, 0, 9, 6, 0, 0, 7, 5, 3, 0, 4, 3, 2, 1],
    #[684, 351, 159, 50, 504, 286, 128, 40, 283, 167, 81, 25, 100, 60, 30, 10, 351, 0, 0, 0, 286, 158, 66, 20, 167, 98, 47, 14, 60, 36, 18, 6, 159, 0, 0, 0, 128, 66, 0, 0, 81, 47, 22, 6, 30, 18, 9, 3, 50, 0, 0, 0, 40, 20, 0, 0, 25, 14, 6, 0, 10, 6, 3, 1],
    #[5029, 2071, 744, 175, 3225, 1511, 535, 125, 1483, 727, 281, 65, 400, 200, 80, 20, 2071, 0, 0, 0, 1511, 684, 221, 50, 727, 354, 135, 30, 200, 100, 40, 10, 744, 0, 0, 0, 535, 221, 0, 0, 281, 135, 50, 10, 80, 40, 16, 4, 175, 0, 0, 0, 125, 50, 0, 0, 65, 30, 10, 0, 20, 10, 4, 1],
    #[25410, 8739, 2606, 490, 14401, 5749, 1687, 315, 5608, 2352, 756, 140, 1225, 525, 175, 35, 8739, 0, 0, 0, 5749, 2205, 581, 105, 2352, 979, 310, 55, 525, 225, 75, 15, 2606, 0, 0, 0, 1687, 581, 0, 0, 756, 310, 95, 15, 175, 75, 25, 5, 490, 0, 0, 0, 315, 105, 0, 0, 140, 55, 15, 0, 35, 15, 5, 1],
    #[99634, 29421, 7506, 1176, 50554, 17586, 4410, 686, 17074, 6258, 1722, 266, 3136, 1176, 336, 56, 29421, 0, 0, 0, 17586, 5852, 1302, 196, 6258, 2275, 616, 91, 1176, 441, 126, 21, 7506, 0, 0, 0, 4410, 1302, 0, 0, 1722, 616, 161, 21, 336, 126, 36, 6, 1176, 0, 0, 0, 686, 196, 0, 0, 266, 91, 21, 0, 56, 21, 6, 1],
    #[325120, 84123, 18762, 2520, 149280, 46020, 10080, 1344, 44514, 14490, 3486, 462, 7056, 2352, 588, 84, 84123, 0, 0, 0, 46020, 13524, 2604, 336, 14490, 4676, 1106, 140, 2352, 784, 196, 28, 18762, 0, 0, 0, 10080, 2604, 0, 0, 3486, 1106, 252, 28, 588, 196, 49, 7, 2520, 0, 0, 0, 1344, 336, 0, 0, 462, 140, 28, 0, 84, 28, 7, 1],
    #[922768, 212487, 42108, 4950, 386838, 107082, 20826, 2430, 103266, 30234, 6462, 750, 14400, 4320, 960, 120, 212487, 0, 0, 0, 107082, 28176, 4782, 540, 30234, 8772, 1842, 204, 4320, 1296, 288, 36, 42108, 0, 0, 0, 20826, 4782, 0, 0, 6462, 1842, 372, 36, 960, 288, 64, 8, 4950, 0, 0, 0, 2430, 540, 0, 0, 750, 204, 36, 0, 120, 36, 8, 1],
    #[2346883, 486882, 86823, 9075, 905025, 227337, 39765, 4125, 218691, 58179, 11187, 1155, 27225, 7425, 1485, 165, 486882, 0, 0, 0, 227337, 54153, 8217, 825, 58179, 15333, 2895, 285, 7425, 2025, 405, 45, 86823, 0, 0, 0, 39765, 8217, 0, 0, 11187, 2895, 525, 45, 1485, 405, 81, 9, 9075, 0, 0, 0, 4125, 825, 0, 0, 1155, 285, 45, 0, 165, 45, 9, 1],
    #[5462600, 1031173, 167167, 15730, 1950157, 448393, 71269, 6655, 430441, 104929, 18337, 1705, 48400, 12100, 2200, 220, 1031173, 0, 0, 0, 448393, 97570, 13387, 1210, 104929, 25333, 4345, 385, 12100, 3025, 550, 55, 167167, 0, 0, 0, 71269, 13387, 0, 0, 18337, 4345, 715, 55, 2200, 550, 100, 10, 15730, 0, 0, 0, 6655, 1210, 0, 0, 1705, 385, 55, 0, 220, 55, 10, 1],
    #[11818092, 2046616, 304161, 26026, 3927352, 832546, 121264, 10296, 797797, 179465, 28743, 2431, 81796, 18876, 3146, 286, 2046616, 0, 0, 0, 832546, 166738, 20878, 1716, 179465, 39974, 6281, 506, 18876, 4356, 726, 66, 304161, 0, 0, 0, 121264, 20878, 0, 0, 28743, 6281, 946, 66, 3146, 726, 121, 11, 26026, 0, 0, 0, 10296, 1716, 0, 0, 2431, 506, 66, 0, 286, 66, 11, 1]]
  (a.getD n #[]).getD j.val 0

set_option maxHeartbeats 6000000 in
theorem rows (n : Nat) (h : n ≤ 10) : orbit n = row n := by
  have tr : ∀ k : Fin 10, ∀ j : Fin 64,
      update (row k.val) j = row (k.val+1) j := by decide +kernel
  induction n with
  | zero => exact funext (show ∀ j : Fin 64, orbit 0 j = row 0 j by decide +kernel)
  | succ n ih =>
    rw [orbit, ih (by omega)]
    exact funext (tr ⟨n, by omega⟩)

theorem seed : orbit 10 = combine rhs (fun i => orbit i.val) := by
  have eq : (fun i : Fin 10 => orbit i.val) = (fun i => row i.val) :=
    funext fun i => rows i.val (by omega)
  rw [eq, rows 10 (by decide)]
  exact funext (show ∀ j : Fin 64, row 10 j = combine rhs (fun i => row i.val) j by decide +kernel)

def after (n : Nat) := total (List.finRange 64) (orbit n)

theorem recurrence (n : Nat) :
    after (n + 10) = rhs (fun i => after (n + i.val)) := by
  apply transfer edges (List.finRange 64) orbit rhs _ _ _ seed n
  · intro u v
    simp only [rhs]
    omega
  · rfl
  · intro k j
    rfl

end MethodLibrary.Rows
