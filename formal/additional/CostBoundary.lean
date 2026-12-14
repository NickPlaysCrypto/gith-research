-- A finite directed graph. Reach is membership in every forward-closed set containing root.
abbrev Graph := List (Nat × Nat)
def Reach (g : Graph) (root v : Nat) : Prop :=
  ∀ p : Nat → Prop, p root → (∀ a b, (a,b) ∈ g → p a → p b) → p v

def visit (xs : List Nat) (e : Nat × Nat) : List Nat :=
  if e.1 ∈ xs ∧ e.2 ∉ xs then e.2 :: xs else xs

theorem foldSafe (p : Nat → Prop) (es : Graph) (xs : List Nat)
    (closed : ∀ a b, (a,b) ∈ es → p a → p b) (init : ∀ v ∈ xs, p v) :
    ∀ v ∈ es.foldl visit xs, p v := by
  induction es generalizing xs with
  | nil => exact init
  | cons e es ih =>
    apply ih
    · exact fun a b h => closed a b (List.mem_cons_of_mem e h)
    · intro v hv
      unfold visit at hv
      split at hv
      · rename_i h
        rcases List.mem_cons.mp hv with h' | h'
        · rw [h']
          exact closed e.1 e.2 (List.mem_cons.mpr (.inl rfl)) (init e.1 h.1)
        · exact init _ h'
      · exact init _ hv

def closedCheck (g : Graph) (xs : List Nat) : Bool :=
  g.all (fun e => decide (e.1 ∈ xs → e.2 ∈ xs))

theorem certify (g : Graph) (root : Nat) (xs : List Nat)
    (seed : root ∈ xs) (scan : g.foldl visit [root] = xs)
    (closed : closedCheck g xs = true) (v : Nat) : Reach g root v ↔ v ∈ xs := by
  constructor
  · intro h
    apply h (fun i => i ∈ xs) seed
    intro a b hab
    exact of_decide_eq_true (List.all_eq_true.mp closed (a,b) hab)
  · intro hv p hp hc
    rw [← scan] at hv
    apply foldSafe p g [root] hc _ v hv
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact hp

-- Order laws on implementations with a common observation and cost model.
structure Measured (α : Type) where
  value : α
  work : Nat

def Improves {X Y : Type} (new old : X → Measured Y) : Prop :=
  ∀ x, (new x).value = (old x).value ∧ (new x).work ≤ (old x).work

def chain {X Y Z : Type} (f : X → Measured Y) (g : Y → Measured Z)
    (x : X) : Measured Z :=
  let a := f x
  let b := g a.value
  ⟨b.value, a.work + b.work⟩

theorem improvesTrans {X Y : Type} (a b c : X → Measured Y)
    (h : Improves a b) (k : Improves b c) : Improves a c := by
  intro x
  exact ⟨(h x).1.trans (k x).1, Nat.le_trans (h x).2 (k x).2⟩

theorem improvesChain {X Y Z : Type} (a b : X → Measured Y) (c d : Y → Measured Z)
    (h : Improves a b) (k : Improves c d) : Improves (chain a c) (chain b d) := by
  intro x
  simp only [chain, (h x).1]
  exact ⟨(k (b x).value).1, Nat.add_le_add (h x).2 (k (b x).value).2⟩

-- A generic fixed-point optimization. Work counts calls to f, including the final probe.
def full {S : Type} (f : S → S) : Nat → S → Measured S
  | 0, x => ⟨x, 0⟩
  | n+1, x =>
    let r := full f n (f x)
    ⟨r.value, r.work+1⟩

def early {S : Type} [DecidableEq S] (f : S → S) : Nat → S → Measured S
  | 0, x => ⟨x, 0⟩
  | n+1, x =>
    let y := f x
    if y = x then ⟨x, 1⟩ else
      let r := early f n y
      ⟨r.value, r.work+1⟩

theorem fullWork {S : Type} (f : S → S) (n : Nat) (x : S) : (full f n x).work = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [full, ih]

theorem fullFixed {S : Type} (f : S → S) (x : S) (hx : f x = x) (n : Nat) :
    (full f n x).value = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [full, hx, ih]

theorem earlyImproves {S : Type} [DecidableEq S] (f : S → S) (n : Nat) :
    Improves (early f n) (full f n) := by
  induction n with
  | zero => intro x; exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    intro x
    simp only [early, full]
    split
    · rename_i hx
      rw [hx, fullFixed f x hx]
      exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    · exact ⟨(ih (f x)).1, Nat.succ_le_succ (ih (f x)).2⟩

-- Every nonstationary step increases rank, which has a fixed finite ceiling.
theorem stabilizes {S : Type} (f : S → S) (inv : S → Prop) (rank : S → Nat) (cap : Nat)
    (keep : ∀ x, inv x → inv (f x)) (bounded : ∀ x, inv x → rank x ≤ cap)
    (grows : ∀ x, inv x → f x ≠ x → rank x < rank (f x))
    (n : Nat) (x : S) (valid : inv x) (fuel : cap < rank x + n) :
    inv (full f n x).value ∧ f (full f n x).value = (full f n x).value := by
  induction n generalizing x with
  | zero => have h := bounded x valid; omega
  | succ n ih =>
    by_cases h : f x = x
    · rw [fullFixed f x h]
      exact ⟨valid, h⟩
    · have up := grows x valid h
      exact ih (f x) (keep x valid) (by omega)

def sweep (g : Graph) (xs : List Nat) := g.foldl visit xs

theorem appendOnly (g : Graph) (xs : List Nat) : xs.Sublist (sweep g xs) := by
  induction g generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons e g ih =>
    have h : xs.Sublist (visit xs e) := by
      unfold visit
      split
      · exact List.Sublist.cons _ (List.Sublist.refl _)
      · exact List.Sublist.refl _
    exact h.trans (ih _)

theorem keepsUnique (g : Graph) (xs : List Nat) (h : xs.Nodup) :
    (sweep g xs).Nodup := by
  induction g generalizing xs with
  | nil => exact h
  | cons e g ih =>
    apply ih (visit xs e)
    unfold visit
    split
    · rename_i add
      exact List.nodup_cons.mpr ⟨add.2, h⟩
    · exact h

theorem stableClosed (g : Graph) (xs : List Nat) (fix : sweep g xs = xs) :
    ∀ a b, (a,b) ∈ g → a ∈ xs → b ∈ xs := by
  induction g with
  | nil => simp
  | cons e g ih =>
    have pre : xs.Sublist (visit xs e) := by
      unfold visit
      split
      · exact List.Sublist.cons _ (List.Sublist.refl _)
      · exact List.Sublist.refl _
    have post := appendOnly g (visit xs e)
    change sweep g (visit xs e) = xs at fix
    rw [fix] at post
    have eq := pre.eq_of_length (Nat.le_antisymm pre.length_le post.length_le)
    rw [← eq] at fix
    intro a b edge ha
    rcases List.mem_cons.mp edge with rfl | tail
    · by_cases hb : b ∈ xs
      · exact hb
      · simp [visit, ha, hb] at eq
    · exact ih fix a b tail ha

def validSet (g : Graph) (root : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ root ∈ xs ∧ (∀ v ∈ xs, Reach g root v)

theorem validSweep (g : Graph) (root : Nat) (xs : List Nat) (h : validSet g root xs) :
    validSet g root (sweep g xs) := by
  refine ⟨keepsUnique g xs h.1, (appendOnly g xs).subset h.2.1, ?_⟩
  exact foldSafe (Reach g root) g xs
    (fun a b edge r p hp hc => hc a b edge (r p hp hc)) h.2.2

theorem finiteRank (g : Graph) (root : Nat) (xs : List Nat) (h : validSet g root xs) :
    xs.length ≤ g.length + 1 := by
  have sub : xs ⊆ root :: g.map Prod.snd := by
    intro v hv
    apply h.2.2 v hv (fun y => y ∈ root :: g.map Prod.snd) (by simp)
    exact fun a b edge _ => List.mem_cons_of_mem root (List.mem_map_of_mem edge)
  simpa using h.1.length_le_of_subset sub

def reviews (g : Graph) (root : Nat) : Measured (List Nat) :=
  early (sweep g) (g.length+1) [root]

theorem reviewsExact (g : Graph) (root : Nat) :
    (reviews g root).value.Nodup ∧
    (∀ v, v ∈ (reviews g root).value ↔ Reach g root v) := by
  have init : validSet g root [root] := by
    refine ⟨by simp, by simp, ?_⟩
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact fun _ hp _ => hp
  have up : ∀ xs, validSet g root xs → sweep g xs ≠ xs → xs.length < (sweep g xs).length := by
    intro xs _ ne
    have h := appendOnly g xs
    exact Nat.lt_of_le_of_ne h.length_le (fun eq => ne (h.eq_of_length eq).symm)
  have done := stabilizes (sweep g) (validSet g root) List.length (g.length+1)
    (validSweep g root) (finiteRank g root) up (g.length+1) [root] init (by simp)
  have ok : validSet g root (reviews g root).value ∧
      sweep g (reviews g root).value = (reviews g root).value := by
    unfold reviews
    rw [(earlyImproves (sweep g) (g.length+1) [root]).1]
    exact done
  refine ⟨ok.1.1, fun v => ⟨ok.1.2.2 v, ?_⟩⟩
  exact fun r => r (fun y => y ∈ (reviews g root).value) ok.1.2.1 (stableClosed g _ ok.2)

theorem reviewsWork (g : Graph) (root : Nat) : (reviews g root).work ≤ g.length + 1 := by
  unfold reviews
  exact Nat.le_trans (earlyImproves (sweep g) _ [root]).2 (Nat.le_of_eq (fullWork _ _ _))

theorem reviewMonotone (g h : Graph) (inc : g ⊆ h) (root : Nat) :
    (reviews g root).value ⊆ (reviews h root).value := by
  intro v hv
  apply ((reviewsExact h root).2 v).mpr
  exact fun p hp hc => ((reviewsExact g root).2 v).mp hv p hp (fun a b e => hc a b (inc e))

-- Independent path semantics for the closure specification.
inductive Route (g : Graph) (root : Nat) : Nat → Prop
  | here : Route g root root
  | next {a b : Nat} : Route g root a → (a,b) ∈ g → Route g root b

theorem pathMeaning (g : Graph) (root v : Nat) : Reach g root v ↔ Route g root v := by
  constructor
  · exact fun r => r (Route g root) .here (fun _ _ h p => .next p h)
  · intro h p hp hc
    induction h with
    | here => exact hp
    | next _ e ih => exact hc _ _ e ih

theorem reviewsPaths (g : Graph) (root v : Nat) :
    v ∈ (reviews g root).value ↔ Route g root v :=
  ((reviewsExact g root).2 v).trans (pathMeaning g root v)

def costEdges (g : Graph) (r : Measured (List Nat)) : Measured (List Nat) :=
  ⟨r.value, r.work * g.length⟩

def reference (g : Graph) (root : Nat) :=
  costEdges g (full (sweep g) (g.length+1) [root])

def checkedReview (g : Graph) (root : Nat) := costEdges g (reviews g root)

theorem reviewImproves (g : Graph) : Improves (checkedReview g) (reference g) := by
  intro root
  have h := earlyImproves (sweep g) (g.length+1) [root]
  exact ⟨(h).1, Nat.mul_le_mul_right g.length h.2⟩

theorem referenceCost (g : Graph) (root : Nat) :
    (reference g root).work = (g.length+1)*g.length := by
  simp only [reference, costEdges, fullWork]

theorem earlyStrict (g : Graph) (root : Nat) (positive : 0 < g.length)
    (quiet : sweep g [root] = [root]) :
    (checkedReview g root).work < (reference g root).work := by
  rw [referenceCost]
  simp only [checkedReview, costEdges, reviews, early, quiet, if_true]
  exact Nat.mul_lt_mul_of_pos_right (by omega) positive

-- A client may branch on the complete answer history stored in its state.
-- It cannot read the cost, time, or private execution of a query.
def session {S X Y : Type} (ask : S → Option X) (update : S → X → Y → S)
    (service : X → Measured Y) : Nat → S → Measured (List (X × Y))
  | 0, _ => ⟨[], 0⟩
  | n+1, s =>
    match ask s with
    | none => ⟨[], 0⟩
    | some x =>
      let y := service x
      let r := session ask update service n (update s x y.value)
      ⟨(x, y.value) :: r.value, y.work + r.work⟩

theorem adaptiveImproves {S X Y : Type} (ask : S → Option X) (update : S → X → Y → S)
    (new old : X → Measured Y) (law : Improves new old) (n : Nat) :
    Improves (session ask update new n) (session ask update old n) := by
  induction n with
  | zero => intro s; exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    intro s
    cases req : ask s with
    | none => simp only [session, req, Nat.le_refl, and_self]
    | some x =>
      have rest := ih (update s x (old x).value)
      simp only [session, req, (law x).1, rest.1]
      exact ⟨True.intro, Nat.add_le_add (law x).2 rest.2⟩

theorem reviewSession {S : Type} (g : Graph) (ask : S → Option Nat)
    (update : S → Nat → List Nat → S) (n : Nat) :
    Improves (session ask update (checkedReview g) n)
      (session ask update (reference g) n) :=
  adaptiveImproves ask update _ _ (reviewImproves g) n

theorem transferGuarantee {X Y : Type} (new old : X → Measured Y)
    (law : Improves new old) (contract : X → Y → Prop) (budget : X → Nat)
    (valid : ∀ x, contract x (old x).value ∧ (old x).work ≤ budget x) (x : X) :
    contract x (new x).value ∧ (new x).work ≤ budget x := by
  rw [(law x).1]
  exact ⟨(valid x).1, Nat.le_trans (law x).2 (valid x).2⟩

-- IO boundary. One request per line, sent by the local adapter.
-- The first token is the number of roots. Each following token is "source,target".
def edgeFromText (s : String) : Option (Nat × Nat) := do
  let [a,b] := s.splitOn "," | none
  return (← a.toNat?, ← b.toNat?)

def request (s : String) : Option (Nat × Graph) := do
  let n :: more := s.splitOn " " | none
  return (← n.toNat?, ← more.mapM edgeFromText)

def main (args : List String) : IO Unit := do
  let run := if args == ["reference"] then reference else checkedReview
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (size, g) := request line.trimAscii.toString
      | throw (IO.userError "bad request")
    for i in List.range size do
      let answer := run g i
      IO.println s!"[{i},{answer.work},{answer.value}]"
-- Extension to the exact Review.lean implementation. The executable client below is a fixture.
-- A caller incurs an extra cost chosen after seeing the first cost. Its returned value is fixed.
def spendAfter {Y : Type} (k : Nat → Nat) (result : Measured Y) : Measured Y :=
  ⟨result.value, result.work + k result.work⟩

-- Equivalent pointwise test: extra downstream spending must fit inside the savings.
theorem savingsTest (k : Nat → Nat) (m n : Nat) (saved : m ≤ n) :
    m + k m ≤ n + k n ↔ k m ≤ k n + (n - m) := by
  omega

-- This characterizes all fixed downstream cost schedules compatible with EVERY such optimization.
theorem safeScheduleIff (k : Nat → Nat) :
    (∀ (f g : Unit → Measured Unit), Improves f g →
      Improves (fun x => spendAfter k (f x)) (fun x => spendAfter k (g x))) ↔
    (∀ m n : Nat, m ≤ n → m + k m ≤ n + k n) := by
  constructor
  · intro h m n le
    exact (h (fun _ => ⟨(), m⟩) (fun _ => ⟨(), n⟩) (fun _ => ⟨rfl,le⟩) ()).2
  · intro safe f g h x
    exact ⟨(h x).1, safe _ _ (h x).2⟩

-- Any strict work saving can be reversed by a cost-sensitive continuation.
theorem arbitraryReversal (m n excess : Nat) (strict : m < n) :
    ∃ k : Nat → Nat, n + k n + excess < m + k m := by
  refine ⟨fun w => if w < n then n + excess + 1 else 0, ?_⟩
  simp only [if_pos strict, if_neg (Nat.lt_irrefl n)]
  omega

-- Universal quantification over callers of this very simple kind forces exact cost equality.
theorem allCallersIff {X Y : Type} (f g : X → Measured Y) :
    (∀ k : Nat → Nat,
      Improves (fun x => spendAfter k (f x)) (fun x => spendAfter k (g x))) ↔
    (∀ x, (f x).value = (g x).value ∧ (f x).work = (g x).work) := by
  constructor
  · intro h x
    have zero := h (fun _ => 0) x
    refine ⟨zero.1, ?_⟩
    have le : (f x).work ≤ (g x).work := zero.2
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨k,hk⟩ := arbitraryReversal _ _ 0 lt
    exact Nat.not_lt_of_ge (h k x).2 hk
  · intro h k x
    simp only [spendAfter, (h x).1, (h x).2, Nat.le_refl, and_self]

-- Fixed answer. A cheap first request causes one extra speculative request at vertex 1.
def speculate (service : Nat → Measured (List Nat)) (root : Nat) : Measured (List Nat) :=
  let r := service root
  ⟨r.value, r.work + if r.work < 2 then (service 1).work else 0⟩

def tinyGraph : Graph := [(1,2)]

theorem concreteReversal :
    Improves (checkedReview tinyGraph) (reference tinyGraph) ∧
    (reference tinyGraph 0).work = 2 ∧ (checkedReview tinyGraph 0).work = 1 ∧
    (speculate (reference tinyGraph) 0).value = [0] ∧
    (speculate (checkedReview tinyGraph) 0).value = [0] ∧
    (speculate (reference tinyGraph) 0).work = 2 ∧
    (speculate (checkedReview tinyGraph) 0).work = 3 := by
  exact ⟨reviewImproves _, by decide +kernel⟩

theorem failsUnderSpeculation :
    ¬ Improves (speculate (checkedReview tinyGraph)) (speculate (reference tinyGraph)) := by
  intro better
  have impossible : 3 ≤ 2 := (better 0).2
  exact (by decide : ¬ (3 ≤ 2)) impossible
