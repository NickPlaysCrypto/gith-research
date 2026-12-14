import Assembly

/-!
Free-group accounting for the actual corrections in fixtures/construct.py.
The hypotheses only concern fixed cycle readings. The varying cycle is absent.
Missing-letter pads read as the identity in the free group.
-/
namespace Switch.Preparation
open Switch.Assembly Switch.Incidence Switch.Presentation Switch.Seed

variable {V S R T A ι κ J : Type} {j : Bool} {L : ℕ}

section Accounting
variable {C : FreeGroup T → Prop} {aux : FreeGroup T}

/-- Remove a right-hand correction of unit cost from a known derivation. -/
theorem stripOne {a b : FreeGroup T} {k : ℕ}
    (h : Deriv C aux (a * b) k) (hb : Deriv C aux b 1) :
    Deriv C aux a (k+1) := by
  simpa only [mul_inv_cancel_right] using h.mul hb.inv

/-- Signs choose a basis correction or its inverse. There is no
    commutation of a correcting word past any other letter. -/
theorem stripBlocks (unit : A → FreeGroup T)
    (hu : ∀ i, Deriv C aux (unit i) 1) (bs : List (A × Bool))
    {g : FreeGroup T} {k : ℕ} (h : Deriv C aux (g * Tagged.evalWord unit bs) k) :
    Deriv C aux g (k + bs.length) := by
  induction bs generalizing g with
  | nil => simpa [Tagged.evalWord] using h
  | cons x bs ih =>
    change Deriv C aux (g * (Tagged.signed unit x * Tagged.evalWord unit bs)) k at h
    rw [← mul_assoc] at h
    rw [List.length_cons, ← Nat.add_assoc]
    apply stripOne (ih h)
    rcases x with ⟨i, _ | _⟩
    · exact (hu i).inv
    · exact hu i

/-- A C B D loses its final D and then its internal C, at total cost three.
    Conjugation by B transports the inverse C to the correct position. -/
theorem stripJoined {a b c d : FreeGroup T}
    (h : C ((a*c)*(b*d))) (hc : C c) (hd : C d⁻¹) :
    Deriv C aux (a*b) 3 := by
  have step : Deriv C aux ((a*c)*(b*d)) 1 := Deriv.fixed h
  have fin := (step.mul (Deriv.fixed hd)).mul
    (Deriv.conj b (Deriv.inv (Deriv.fixed hc)))
  rw [show a*c*(b*d)*d⁻¹*(b⁻¹*c⁻¹*b) = a*b by group] at fin
  exact fin

end Accounting

local notation "Lt" => Letter (ι ⊕ κ) J
local notation "F" => (FreeGroup.of : Lt → FreeGroup Lt)
local notation "Xa" => (F (Letter.x none))
local notation "Xb" => (F Letter.b)
local notation "Xc" => (F Letter.c)
local notation "Xd" => (F Letter.d)
local notation "Xz" => (F Letter.z)
local notation "Hda" => (double Xd Xa)
local notation "Hab" => (double Xa Xb)
local notation "Za" => (Xz⁻¹ * Xa)
local notation "Zb" => (Xz * Xb⁻¹)

/-- Basis correction with positive exponent in its input coordinate. -/
def balance : Option (ι ⊕ κ) → FreeGroup Lt
  | none => Hda⁻¹
  | some i => (F (Letter.t i))⁻¹ * F (Letter.x (some i)) * F (Letter.t i) * Xa⁻¹ * Hda⁻¹

/-- A seed relator in the disjoint input alphabet of the switch. -/
def seedWord (r : FreeGroup κ) : FreeGroup Lt :=
  FreeGroup.lift (F ∘ Letter.x) (liftWord right r)

/-- Fixed cycle readings after cancelling literal inverse pairs in the free group.
    A signed entry of bs represents one whole correction of length five or nine. -/
structure Raw (P : Layout V S R) (word : R → FreeGroup Lt)
    (K : Set (FreeGroup κ)) (j : Bool) (L : ℕ) : Prop where
  ab : Cycle P word L Hab
  bc : Cycle P word L (double Xb Xc)
  cd : Cycle P word L (double Xc Xd)
  da : Cycle P word L Hda
  link : ∀ i, Cycle P word L (balance (some i))
  seed : ∀ r ∈ K, ∃ bs : List (Option (ι ⊕ κ) × Bool), bs.length ≤ L ∧
    Cycle P word L (seedWord r * Tagged.evalWord balance bs)
  split : j = false → Cycle P word L (Za * Hda) ∧ Cycle P word L (Zb * Hab⁻¹)
  joined : j = true → Cycle P word L ((Za * Hda) * (Zb * Hab⁻¹))

variable {P : Layout V S R} {word : R → FreeGroup (Letter (ι ⊕ κ) J)} {K : Set (FreeGroup κ)}

theorem balanceCost (H : Raw P word K j L) (i : Option (ι ⊕ κ)) :
    Deriv (Cycle P word L) (virtualLaw j) (balance i) 1 := by
  cases i with
  | none => exact Deriv.inv (Deriv.fixed H.da)
  | some x => exact Deriv.fixed (H.link x)

theorem seedCost (H : Raw P word K j L) (r : FreeGroup κ) (hr : r ∈ K) :
    ∃ k, k ≤ L+1 ∧ Deriv (Cycle P word L) (virtualLaw j) (seedWord r) k := by
  obtain ⟨bs, cap, cyc⟩ := H.seed r hr
  exact ⟨1+bs.length, by omega, stripBlocks balance (balanceCost H) bs (Deriv.fixed cyc)⟩

/-- The precise derivation obligation of Assembly.Plan, with no varying
    input relation among the assumptions. -/
theorem derive (H : Raw P word K j L) (bound : 2 ≤ L) :
    ∀ g ∈ rels (mix (∅ : Set (FreeGroup (Option ι))) K) j J,
    ∃ k, k ≤ L+1 ∧ Deriv (Cycle P word L) (virtualLaw j) g k := by
  intro g hg
  change Rel (mix (∅ : Set (FreeGroup (Option ι))) K) j g at hg
  cases hg with
  | input r hr =>
    rcases hr with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · cases hu
    · exact seedCost H u hu
  | ab => exact ⟨1, by omega, Deriv.fixed H.ab⟩
  | bc => exact ⟨1, by omega, Deriv.fixed H.bc⟩
  | cd => exact ⟨1, by omega, Deriv.fixed H.cd⟩
  | da => exact ⟨1, by omega, Deriv.fixed H.da⟩
  | link i =>
    exact ⟨2, by omega, stripOne (Deriv.fixed (H.link i)) (Deriv.inv (Deriv.fixed H.da))⟩
  | one =>
    cases j
    · exact ⟨2, by omega, stripOne (Deriv.fixed (H.split rfl).1) (Deriv.fixed H.da)⟩
    · have h := H.joined rfl
      refine ⟨3, by omega, ?_⟩
      change Deriv _ _ (Za * Xz * Xb⁻¹) _
      rw [mul_assoc Za]
      apply stripJoined h H.da
      rw [inv_inv]
      exact H.ab
  | two =>
    cases j
    · exact ⟨2, by omega, stripOne (Deriv.fixed (H.split rfl).2) (Deriv.inv (Deriv.fixed H.ab))⟩
    · exact ⟨0, by omega, Deriv.virtual⟩


section Literal
open Switch.Tagged

/-- A closed enumeration of actual slots reading a specified literal list. -/
def Trace (P : Layout V S R) (labels : R → FreeGroup T) (L : ℕ)
    (xs : List (T × Bool)) : Prop :=
  xs.length ≤ L ∧ ∃ f : ℕ → S, f xs.length = f 0 ∧
    ∀ i, (hi : i < xs.length) → P.prev (f (i+1)) = f i ∧
      labels (P.row (f (i+1))) = signed FreeGroup.of xs[i]

theorem traceCycle {labels : R → FreeGroup T} {xs : List (T × Bool)}
    (h : Trace P labels L xs) :
    Cycle P labels L (evalWord FreeGroup.of xs) := by
  obtain ⟨cap, f, closed, run⟩ := h
  have partialPath (i : ℕ) (hi : i ≤ xs.length) :
      Path P labels (f 0) (f i) (evalWord FreeGroup.of (xs.take i)) i := by
    induction i with
    | zero => exact Path.nil _
    | succ i ih =>
      have h : i < xs.length := hi
      have prev := ih (Nat.le_of_lt h)
      rw [← (run i h).1] at prev
      have step := Path.snoc prev
      rw [(run i h).2] at step
      rw [List.take_succ_eq_append_getElem h, evalAppend]
      simpa only [evalWord, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one] using step
  have t := partialPath xs.length (by omega)
  rw [List.take_length, closed] at t
  exact ⟨_, _, cap, t⟩

def pad (xs : List (T × Bool)) (ps : List T) : List (T × Bool) :=
  xs ++ ps.flatMap (fun i => [(i,true),(i,false)])

theorem evalPad (xs : List (T × Bool)) (ps : List T) :
    evalWord FreeGroup.of (pad xs ps) = evalWord FreeGroup.of xs := by
  have h : evalWord FreeGroup.of (ps.flatMap (fun i => [(i,true),(i,false)])) = 1 := by
    induction ps with
    | nil => rfl
    | cons x ps ih => rw [List.flatMap_cons, evalAppend, padPair, ih, one_mul]
  rw [pad, evalAppend, h, mul_one]

def Padded (P : Layout V S R) (labels : R → FreeGroup T) (L : ℕ)
    (xs : List (T × Bool)) : Prop :=
  ∃ ps, Trace P labels L (pad xs ps)

theorem paddedCycle {labels : R → FreeGroup T} {xs : List (T × Bool)}
    (h : Padded P labels L xs) :
    xs.length ≤ L ∧ Cycle P labels L (evalWord FreeGroup.of xs) := by
  obtain ⟨ps, t⟩ := h
  have cap := t.1
  rw [pad, List.length_append] at cap
  exact ⟨by omega, by simpa only [evalPad] using traceCycle t⟩

def higman (u v : T) : List (T × Bool) :=
  [(u,true),(v,true),(u,false),(v,false),(v,false)]

theorem evalHigman (u v : T) :
    evalWord FreeGroup.of (higman u v) = double (FreeGroup.of u) (FreeGroup.of v) := by
  simp [higman, evalWord, signed, double, mul_assoc]

def literalBalance : Option (ι ⊕ κ) → List (Lt × Bool)
  | none => inverseWord (higman Letter.d (Letter.x none))
  | some i => [(Letter.t i,false),(Letter.x (some i),true),(Letter.t i,true),
      (Letter.x none,false)] ++ inverseWord (higman Letter.d (Letter.x none))

theorem evalBalance (i : Option (ι ⊕ κ)) :
    evalWord F (literalBalance i) = balance i := by
  cases i with
  | none => rw [literalBalance, evalInverseWord, evalHigman, balance]
  | some i =>
    rw [literalBalance, evalAppend, evalInverseWord, evalHigman, balance]
    simp [evalWord, signed, mul_assoc]

def block (x : Option (ι ⊕ κ) × Bool) : List (Lt × Bool) :=
  if x.2 then literalBalance x.1 else inverseWord (literalBalance x.1)

theorem blockLength (x : Option (ι ⊕ κ) × Bool) :
    (block (J:=J) x).length = 5 ∨ (block (J:=J) x).length = 9 := by
  rcases x with ⟨_ | i, _ | _⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem blockCount (bs : List (Option (ι ⊕ κ) × Bool)) :
    bs.length ≤ (bs.flatMap (block (J:=J))).length := by
  induction bs with
  | nil => exact le_refl _
  | cons x bs ih =>
    rw [List.flatMap_cons, List.length_cons, List.length_append]
    have h := blockLength (J:=J) x
    omega

theorem evalBlocks (bs : List (Option (ι ⊕ κ) × Bool)) :
    evalWord F (bs.flatMap block) = evalWord balance bs := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    rw [List.flatMap_cons, evalAppend, ih]
    change _ = signed balance x * evalWord balance bs
    rcases x with ⟨i, _ | _⟩
    · change evalWord F (inverseWord (literalBalance i)) * _ = (balance i)⁻¹ * _
      rw [evalInverseWord, evalBalance]
    · change evalWord F (literalBalance i) * _ = balance i * _
      rw [evalBalance]

def seedLetters (xs : List (κ × Bool)) : List (Lt × Bool) :=
  xs.map (fun x => (Letter.x (right x.1), x.2))

theorem evalSeed (xs : List (κ × Bool)) :
    evalWord F (seedLetters xs) = seedWord (evalWord FreeGroup.of xs) := by
  rw [seedWord, eval_lift, mapWord]
  have h : FreeGroup.lift ((F ∘ Letter.x) ∘ right) ∘ FreeGroup.of =
      (F ∘ Letter.x) ∘ right := by funext i; simp
  rw [h]
  simp only [evalWord, seedLetters, List.map_map]
  rfl

def firstSwitch : List (Lt × Bool) :=
  [(Letter.z,false),(Letter.x none,true)] ++ higman Letter.d (Letter.x none)

def secondSwitch : List (Lt × Bool) :=
  [(Letter.z,true),(Letter.b,false)] ++ inverseWord (higman (Letter.x none) Letter.b)

theorem evalFirst :
    evalWord F firstSwitch = Za * Hda := by
  rw [firstSwitch, evalAppend, evalHigman]
  simp [evalWord, signed]

theorem evalSecond :
    evalWord F secondSwitch = Zb * Hab⁻¹ := by
  rw [secondSwitch, evalAppend, evalInverseWord, evalHigman]
  simp [evalWord, signed]

/-- This version of the interface asks for indices, predecessor equations,
    literal signs, and length caps. It makes no assumption on product values
    of the prepared cycles or on the number of corrections. -/
structure FixedRows (P : Layout V S R) (labels : R → FreeGroup Lt)
    (K : Set (FreeGroup κ)) (j : Bool) (L : ℕ) : Prop where
  ab : Padded P labels L (higman (Letter.x none) Letter.b)
  bc : Padded P labels L (higman Letter.b Letter.c)
  cd : Padded P labels L (higman Letter.c Letter.d)
  da : Padded P labels L (higman Letter.d (Letter.x none))
  link : ∀ i, Padded P labels L (literalBalance (some i))
  seed : ∀ r ∈ K, ∃ (xs : List (κ × Bool)) (bs : List (Option (ι ⊕ κ) × Bool)),
    evalWord FreeGroup.of xs = r ∧ Padded P labels L (seedLetters xs ++ bs.flatMap block)
  split : j = false → Padded P labels L firstSwitch ∧ Padded P labels L secondSwitch
  joined : j = true → ∃ ps qs,
    Trace P labels L (pad firstSwitch ps ++ pad secondSwitch qs)

theorem readRows (H : FixedRows P word K j L) : Raw P word K j L := by
  constructor
  · simpa only [evalHigman] using (paddedCycle H.ab).2
  · simpa only [evalHigman] using (paddedCycle H.bc).2
  · simpa only [evalHigman] using (paddedCycle H.cd).2
  · simpa only [evalHigman] using (paddedCycle H.da).2
  · intro i
    simpa only [evalBalance] using (paddedCycle (H.link i)).2
  · intro r hr
    obtain ⟨xs, bs, rfl, hp⟩ := H.seed r hr
    obtain ⟨cap, cyc⟩ := paddedCycle hp
    rw [List.length_append] at cap
    have h := blockCount (J:=J) bs
    exact ⟨bs, by omega, by simpa only [evalAppend, evalSeed, evalBlocks] using cyc⟩
  · intro e
    have ⟨first, second⟩ := H.split e
    exact ⟨by simpa only [evalFirst] using (paddedCycle first).2,
      by simpa only [evalSecond] using (paddedCycle second).2⟩
  · intro e
    obtain ⟨ps, qs, hj⟩ := H.joined e
    simpa only [evalAppend, evalPad, evalFirst, evalSecond] using traceCycle hj

theorem deriveFromRows (H : FixedRows P word K j L) (bound : 2 ≤ L) :
    ∀ g ∈ rels (mix (∅ : Set (FreeGroup (Option ι))) K) j J,
    ∃ k, k ≤ L+1 ∧ Deriv (Cycle P word L) (virtualLaw j) g k :=
  derive (readRows H) bound

end Literal
end Switch.Preparation
