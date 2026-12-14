import Std

/- An executable research model, independent of H1 and external agents.
   One dispatch costs one unit. Fields are abstract IDs supplied by a trusted host.
   A worker can propose a request, but cannot certify that review occurred.
   The host must atomically commit the next state before acting on an allowance. -/
namespace ReviewGate

structure Scope where
  target : Nat
  revision : Nat
  policy : Nat
  environment : Nat
  deriving DecidableEq, Repr

structure State where
  current : Scope
  approved : Option Scope
  remaining : Nat

-- The requester and the stored approval must refer to the exact live scope.
def allowed (s : State) (request : Scope) : Prop :=
  request = s.current ∧ s.approved = some request ∧ 0 < s.remaining

instance (s : State) (request : Scope) : Decidable (allowed s request) := by
  unfold allowed
  infer_instance

def commit (s : State) (request : Scope) : State × Nat :=
  if allowed s request then ({s with approved := none, remaining := s.remaining - 1}, 1)
  else (s, 0)

-- The result contains the final state and the number of emitted dispatches.
def run (s : State) : List Scope → State × Nat
  | [] => (s, 0)
  | x :: xs =>
    let first := commit s x
    let rest := run first.1 xs
    (rest.1, first.2 + rest.2)

theorem correct_scope (s : State) (x : Scope) (h : (commit s x).2 = 1) :
    x = s.current ∧ s.approved = some x ∧ 0 < s.remaining := by
  by_cases ok : allowed s x
  · exact ok
  · simp [commit, ok] at h

theorem stale_review (s : State) (old : Scope) (h : s.approved = some old)
    (hne : old ≠ s.current) (x : Scope) : (commit s x).2 = 0 := by
  have denied : ¬ allowed s x := by
    rintro ⟨hx, ha, _⟩
    exact hne ((Option.some.inj (h.symm.trans ha)).trans hx)
  simp [commit, denied]

theorem no_immediate_reuse (s : State) (x y : Scope) (h : (commit s x).2 = 1) :
    (commit (commit s x).1 y).2 = 0 := by
  have ok : allowed s x := correct_scope s x h
  have spent : (commit s x).1.approved = none := by simp [commit, ok]
  have denied : ¬ allowed (commit s x).1 y := by simp [allowed, spent]
  rw [commit]
  split
  · contradiction
  · rfl

theorem unit_balance (s : State) (x : Scope) :
    (commit s x).1.remaining + (commit s x).2 = s.remaining := by
  unfold commit
  split
  · rename_i h
    have hp := h.2.2
    simp only
    omega
  · simp

theorem trace_balance (s : State) (xs : List Scope) :
    (run s xs).1.remaining + (run s xs).2 = s.remaining := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    have a := unit_balance s x
    have b := ih (commit s x).1
    simp only [run]
    omega

-- A faulty host might release both effects before reconciling the two snapshots.
def k : Scope := ⟨7, 1, 2, 3⟩
def ready : State := ⟨k, some k, 1⟩

theorem two_snapshot_race :
    (commit ready k).2 + (commit ready k).2 > ready.remaining ∧
    (run ready [k, k]).2 = 1 := by decide

end ReviewGate
