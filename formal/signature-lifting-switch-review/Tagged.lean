import Contractible

/-!
Literal signed words for §§2,4,5. The source alphabet is X. We use two
fresh names for D,E and then the H1 alphabet with a marker and a buffer.
All indexing is on lists before any reduction. A true sign means positive.
-/
namespace Switch.Tagged
open Switch.Contractible Switch.OneRelation

theorem coverage {n i : ℕ} (hi : i ≤ 10*n+9) :
    ∃ j : ℕ, j ≤ n ∧ 5+10*j ≤ i+5 ∧ i ≤ 5+10*j+5 := by
  exact ⟨i / 10, by omega, by omega, by omega⟩

theorem checkpointBounds {n j : ℕ} (hj : j ≤ n) :
    0 < 3+10*j ∧ 3+10*j < 5+10*j ∧ 5+10*j < 7+10*j ∧ 7+10*j ≤ 10*n+9 := by
  omega

theorem sixDistinct {j : ℕ} (hj : 0 < j) :
    [7+10*j, 7, 5, 5+10*j, 3, 3+10*j].Nodup := by
  simp [List.nodup_cons]
  omega

variable {X A G : Type} [Group G]

def signed (ρ : A → G) (x : A × Bool) : G :=
  if x.2 then ρ x.1 else (ρ x.1)⁻¹

def evalWord (ρ : A → G) (w : List (A × Bool)) : G :=
  (w.map (signed ρ)).prod

theorem evalAppend (ρ : A → G) (v w : List (A × Bool)) :
    evalWord ρ (v ++ w) = evalWord ρ v * evalWord ρ w := by
  simp [evalWord]

/-- Every signed occurrence has the correct conjugation law. -/
theorem signedMitosis (ρ : A → G) (d e : G)
    (hm : ∀ x, d⁻¹ * ρ x * d = ρ x * (e⁻¹ * ρ x * e))
    (hc : ∀ x y, Commute (e⁻¹ * ρ x * e) (ρ y))
    (x : A × Bool) :
    d⁻¹ * signed ρ x * d = signed ρ x * (e⁻¹ * signed ρ x * e) := by
  rcases x with ⟨x, _ | _⟩
  · exact invMitosis (hm x) (hc x x)
  · exact hm x

theorem signedCommute (ρ : A → G) (e : G)
    (hc : ∀ x y, Commute (e⁻¹ * ρ x * e) (ρ y))
    (x y : A × Bool) : Commute (e⁻¹ * signed ρ x * e) (signed ρ y) := by
  rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩
  · simpa [signed, mul_assoc] using (hc x y).inv_left.inv_right
  · simpa [signed, mul_assoc] using (hc x y).inv_left
  · exact (hc x y).inv_right
  · exact hc x y

/-- Positive generator relations imply all signed-word identities. -/
theorem wordMitosis (ρ : A → G) (d e : G)
    (hm : ∀ x, d⁻¹ * ρ x * d = ρ x * (e⁻¹ * ρ x * e))
    (hc : ∀ x y, Commute (e⁻¹ * ρ x * e) (ρ y))
    (w : List (A × Bool)) :
    d⁻¹ * evalWord ρ w * d = evalWord ρ w * (e⁻¹ * evalWord ρ w * e) := by
  apply listMitosis
  · intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact signedMitosis ρ d e hm hc x
  · intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact signedCommute ρ e hc x y

/-- The protective substitution on one literal, in the H1 alphabet. -/
def pair (a : A × Bool) : List (Alphabet A × Bool) :=
  if a.2 then [(some (some a.1),true), (some none,false)]
  else [(some none,true), (some (some a.1),false)]

def protect (ρ : Alphabet A → G) (x : A) : G :=
  ρ (some (some x)) * (ρ (some none))⁻¹

theorem pairLength (a : A × Bool) : (pair a).length = 2 := by
  rcases a with ⟨a, _ | _⟩ <;> rfl

theorem evalPair (ρ : Alphabet A → G) (a : A × Bool) :
    evalWord ρ (pair a) = signed (protect ρ) a := by
  rcases a with ⟨a, _ | _⟩ <;> simp [evalWord, pair, signed, protect]

/-- Also applies to every fixed relator, without a sign restriction. -/
theorem evalSigma (ρ : Alphabet A → G) (w : List (A × Bool)) :
    evalWord ρ (w.flatMap pair) = evalWord (protect ρ) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, evalAppend, evalPair, ih]
    rfl

def src (x : X) : Option (Option X) := some (some x)
def dName : Option (Option X) := none
def eName : Option (Option X) := some none

def tag : List (Alphabet (Option (Option X)) × Bool) :=
  [(eName,true), (eName,false), (dName,true), (dName,false)].flatMap pair

def chunk (x : X × Bool) : List (Alphabet (Option (Option X)) × Bool) :=
  tag ++ pair (src x.1, x.2)

def start (w : List (X × Bool)) : List (Alphabet (Option (Option X)) × Bool) :=
  (none,true) :: w.flatMap chunk

def raw (w : List (X × Bool)) : List (Alphabet (Option (Option X)) × Bool) :=
  start w ++ tag

theorem tagLength : (tag (X:=X)).length = 8 := rfl

theorem chunkLength (x : X × Bool) : (chunk x).length = 10 := by
  rw [chunk, List.length_append, tagLength, pairLength]

theorem startLength (w : List (X × Bool)) : (start w).length = 1 + 10*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [start, List.flatMap_cons, List.length_cons, List.length_append, chunkLength] at *
    omega

theorem rawLength (w : List (X × Bool)) : (raw w).length = 10*w.length+9 := by
  rw [raw, List.length_append, startLength, tagLength]
  omega

theorem cut (w : List (X × Bool)) (j : ℕ) :
    ∃ rest, raw w = start (w.take j) ++ (tag ++ rest) := by
  suffices ∀ v : List (X × Bool), ∃ rest, v.flatMap chunk ++ tag = tag ++ rest by
    obtain ⟨rest, h⟩ := this (w.drop j)
    refine ⟨rest, ?_⟩
    unfold raw start
    rw [← h, List.cons_append, List.cons_append, ← List.append_assoc,
        ← List.flatMap_append, List.take_append_drop]
  intro v
  cases v with
  | nil => exact ⟨[], by simp⟩
  | cons x v =>
    exact ⟨pair (src x.1, x.2) ++ (v.flatMap chunk ++ tag), by
      simp only [List.flatMap_cons, chunk, List.append_assoc]⟩

theorem prefixCut (w : List (X × Bool)) {j k : ℕ} (hj : j ≤ w.length) (hk : k ≤ 8) :
    (raw w).take (1+k+10*j) = start (w.take j) ++ tag.take k := by
  obtain ⟨rest, h⟩ := cut w j
  have len : 1+k+10*j = (start (w.take j)).length + k := by
    rw [startLength, List.length_take, min_eq_left hj]
    omega
  rw [h, len, List.take_length_add_append,
      List.take_append_of_le_length (show k ≤ (tag (X:=X)).length from hk)]

variable (ρ : Alphabet (Option (Option X)) → G)

theorem evalTag : evalWord ρ tag = 1 := by
  rw [tag, evalSigma]
  simp [evalWord, signed]

theorem evalStart (w : List (X × Bool)) :
    evalWord ρ (start w) = ρ none * evalWord (protect ρ ∘ src) w := by
  have h : evalWord ρ (w.flatMap chunk) = evalWord (protect ρ ∘ src) w := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.flatMap_cons, evalAppend, chunk, evalAppend, evalTag, one_mul, evalPair, ih]
      rfl
  rw [← h]
  rfl

theorem evalRaw (w : List (X × Bool)) :
    evalWord ρ (raw w) = ρ none * evalWord (protect ρ ∘ src) w := by
  rw [raw, evalAppend, evalTag, mul_one, evalStart]

theorem tagTwo : evalWord ρ (tag.take 2) = protect ρ eName := by
  change evalWord ρ ([(eName,true)].flatMap pair) = _
  rw [evalSigma]
  simp [evalWord, signed]

theorem tagFour : evalWord ρ (tag.take 4) = 1 := by
  change evalWord ρ ([(eName,true), (eName,false)].flatMap pair) = _
  rw [evalSigma]
  simp [evalWord, signed]

theorem tagSix : evalWord ρ (tag.take 6) = protect ρ dName := by
  change evalWord ρ ([(eName,true), (eName,false), (dName,true)].flatMap pair) = _
  rw [evalSigma]
  simp [evalWord, signed]

/-- Integration of the exact slot recurrence on any literal segment. -/
theorem integrate (η : A → G) (w : List (A × Bool)) (a : ℕ → G)
    (hr : ∀ k, (hk : k < w.length) → a (k+1) = a k * signed η w[k])
    {i : ℕ} (hi : i ≤ w.length) :
    a i = a 0 * evalWord η (w.take i) := by
  induction i with
  | zero => simp [evalWord]
  | succ i ih =>
    have h : i < w.length := hi
    rw [hr i h, ih (Nat.le_of_lt h), List.take_succ_eq_append_getElem h,
        evalAppend, mul_assoc]
    simp [evalWord]

/-- The three actual unreduced checkpoint positions in the observed cycle
    under the exact signed slot recurrence. The cycle may continue past q. -/
theorem checkpoints (w : List (X × Bool)) (a : ℕ → G)
    (hr : ∀ k, (hk : k < (raw w).length) → a (k+1) = a k * signed ρ (raw w)[k])
    {j : ℕ} (hj : j ≤ w.length) :
    a (5+10*j) = a 0 * (ρ none * evalWord (protect ρ ∘ src) (w.take j)) ∧
    a (7+10*j) = a (5+10*j) * protect ρ dName ∧
    a (3+10*j) = a (5+10*j) * protect ρ eName := by
  have hk (k : ℕ) (h : k ≤ 8) :
      a (1+k+10*j) = a 0 * (ρ none * evalWord (protect ρ ∘ src) (w.take j)) *
        evalWord ρ (tag.take k) := by
    rw [integrate ρ (raw w) a hr (show 1+k+10*j ≤ (raw w).length by rw [rawLength]; omega),
        prefixCut w hj h, evalAppend, evalStart, ← mul_assoc (a 0)]
  have u := hk 4 (by decide)
  rw [tagFour, mul_one] at u
  have v := hk 6 (by decide)
  rw [tagSix, ← u] at v
  have t := hk 2 (by decide)
  rw [tagTwo, ← u] at t
  exact ⟨u, v, t⟩

def ratio (a : ℕ → G) (i j : ℕ) : G := (a i)⁻¹ * a (i+10*j)

def probe (a : ℕ → G) (j : ℕ) : G :=
  (ratio a 7 j)⁻¹ * ratio a 5 j * ratio a 3 j

theorem prefixRatio (w : List (X × Bool)) (a : ℕ → G)
    (hr : ∀ k, (hk : k < (raw w).length) → a (k+1) = a k * signed ρ (raw w)[k])
    {j : ℕ} (hj : j ≤ w.length) :
    ratio a 5 j = evalWord (protect ρ ∘ src) (w.take j) := by
  have h0 : a 5 = a 0 * ρ none := by
    simpa [evalWord] using (checkpoints ρ w a hr (Nat.zero_le _)).1
  rw [ratio, (checkpoints ρ w a hr hj).1, h0]
  group

/-- The 12-edge test evaluates to the identity in every group satisfying
    the two positive-generator relations. The marker need not be trivial. -/
theorem probeNull (w : List (X × Bool)) (a : ℕ → G)
    (hr : ∀ k, (hk : k < (raw w).length) → a (k+1) = a k * signed ρ (raw w)[k])
    (hm : ∀ x, (protect ρ dName)⁻¹ * protect ρ (src x) * protect ρ dName =
      protect ρ (src x) * ((protect ρ eName)⁻¹ * protect ρ (src x) * protect ρ eName))
    (hc : ∀ x y, Commute ((protect ρ eName)⁻¹ * protect ρ (src x) * protect ρ eName)
      (protect ρ (src y)))
    {j : ℕ} (hj : j ≤ w.length) :
    probe a j = 1 := by
  obtain ⟨_, v, t⟩ := checkpoints ρ w a hr hj
  obtain ⟨_, v0, t0⟩ := checkpoints ρ w a hr (Nat.zero_le _)
  change a 7 = a 5 * protect ρ dName at v0
  change a 3 = a 5 * protect ρ eName at t0
  have h := wordMitosis (protect ρ ∘ src) (protect ρ dName) (protect ρ eName)
    hm hc (w.take j)
  rw [← prefixRatio ρ w a hr hj, ratio] at h
  unfold probe ratio
  rw [mul_assoc, v, v0, t, t0, checkpointIdentity _ _ _ _ h, inv_mul_cancel]

theorem mapWord {H : Type} [Group H] (f : G →* H) (η : A → G)
    (w : List (A × Bool)) : f (evalWord η w) = evalWord (f ∘ η) w := by
  induction w with
  | nil => simp [evalWord]
  | cons x w ih =>
    change f (signed η x * evalWord η w) = signed (f ∘ η) x * evalWord (f ∘ η) w
    rw [map_mul, ih]
    rcases x with ⟨x, _ | _⟩ <;> simp [signed]

/-- The list substitution is H1's group homomorphism on all signed relators. -/
theorem sigmaFree (w : List (A × Bool)) :
    evalWord FreeGroup.of (w.flatMap pair) = sub (evalWord FreeGroup.of w) := by
  rw [evalSigma, mapWord]
  have hp : protect (FreeGroup.of (α:=Alphabet A)) = sub ∘ FreeGroup.of := by
    funext x
    simp [protect, sub, diff]
  rw [hp]

/-- H1's one varying relation with input the inverse source word. -/
theorem rawFree (w : List (X × Bool)) :
    evalWord FreeGroup.of (raw w) =
      test ((evalWord (FreeGroup.of ∘ src) w)⁻¹) := by
  rw [evalRaw, test, map_inv, inv_inv, mapWord]
  have hp : protect (FreeGroup.of (α:=Alphabet (Option (Option X)))) ∘ src =
      sub ∘ FreeGroup.of ∘ src := by
    funext x
    simp [protect, sub, diff]
  rw [hp]

/-- The two families of literal relators before protection, in compiler order. -/
def mitosisWord (x : X) : List (Option (Option X) × Bool) :=
  [(dName,false),(src x,true),(dName,true),(eName,false),
   (src x,false),(eName,true),(src x,false)]

def commuteWord (x y : X) : List (Option (Option X) × Bool) :=
  [(eName,false),(src x,true),(eName,true),(src y,true),
   (eName,false),(src x,false),(eName,true),(src y,false)]

theorem mitosisRelation (x : X) :
    evalWord ρ ((mitosisWord x).flatMap pair) = 1 ↔
    (protect ρ dName)⁻¹ * protect ρ (src x) * protect ρ dName =
      protect ρ (src x) * ((protect ρ eName)⁻¹ * protect ρ (src x) * protect ρ eName) := by
  rw [evalSigma, ← mul_inv_eq_one (a := (protect ρ dName)⁻¹ * _ * _)]
  simp [mitosisWord, evalWord, signed, mul_assoc]

theorem commuteRelationIff (x y : X) :
    evalWord ρ ((commuteWord x y).flatMap pair) = 1 ↔
    Commute ((protect ρ eName)⁻¹ * protect ρ (src x) * protect ρ eName)
      (protect ρ (src y)) := by
  rw [evalSigma]
  change _ ↔ _ * protect ρ (src y) = protect ρ (src y) * _
  rw [← mul_inv_eq_one (b := protect ρ (src y) * _)]
  simp [commuteWord, evalWord, signed, mul_assoc]

/-- Only the two families of short fixed words are needed besides the
    literal slot recurrence. No relation on the source or marker is used. -/
theorem probeNullFromFixed (w : List (X × Bool)) (a : ℕ → G)
    (hr : ∀ k, (hk : k < (raw w).length) → a (k+1) = a k * signed ρ (raw w)[k])
    (hm : ∀ x, evalWord ρ ((mitosisWord x).flatMap pair) = 1)
    (hc : ∀ x y, evalWord ρ ((commuteWord x y).flatMap pair) = 1)
    {j : ℕ} (hj : j ≤ w.length) : probe a j = 1 :=
  probeNull ρ w a hr (fun x => (mitosisRelation ρ x).mp (hm x))
    (fun x y => (commuteRelationIff ρ x y).mp (hc x y)) hj

/-- Every private two-letter link is taken in its traversal order. -/
theorem chainValue (q : ℕ → G) {n : ℕ} (link : ∀ i, i+1 < n → q i * q (i+1) = 1)
    {i : ℕ} (hi : i < n) : q i = if i % 2 = 0 then q 0 else (q 0)⁻¹ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : q (i+1) = (q i)⁻¹ := by
      rw [← mul_right_inj (q i), link i hi, mul_inv_cancel]
    rw [h, ih (by omega)]
    split_ifs <;> first | rfl | exact inv_inv _ | omega

theorem comparisonNull (q : ℕ → G) {n : ℕ} (link : ∀ i, i+1 < n → q i * q (i+1) = 1)
    {i : ℕ} (hi : i < n) :
    q i * (if i % 2 = 0 then q 0 else (q 0)⁻¹)⁻¹ = 1 :=
  mul_inv_eq_one.mpr (chainValue q link hi)

theorem wrapPair (q : ℕ → G) {n : ℕ} (link : ∀ i, i+1 < n → q i * q (i+1) = 1)
    (pos : 0 < n) (even : n % 2 = 0) : q (n-1) * q 0 = 1 := by
  rw [chainValue q link (show n-1 < n by omega), if_neg (by omega), inv_mul_cancel]

theorem cycleNull (η : A → G) (w : List (A × Bool)) (a : ℕ → G)
    (hr : ∀ k, (hk : k < w.length) → a (k+1) = a k * signed η w[k])
    (cl : a w.length = a 0) : evalWord η w = 1 := by
  have hh := integrate η w a hr (le_refl _)
  rw [cl, List.take_length] at hh
  exact mul_left_cancel (hh.symm.trans (mul_one _).symm)

theorem padPair (η : A → G) (x : A) :
    evalWord η [(x,true),(x,false)] = 1 := by simp [evalWord, signed]

def inverseWord (w : List (A × Bool)) : List (A × Bool) :=
  w.reverse.map (fun x => (x.1, !x.2))

theorem evalInverseWord (η : A → G) (w : List (A × Bool)) :
    evalWord η (inverseWord w) = (evalWord η w)⁻¹ := by
  induction w with
  | nil => simp [evalWord, inverseWord]
  | cons x w ih =>
    have h : inverseWord (x :: w) = inverseWord w ++ [(x.1, !x.2)] := by
      simp [inverseWord]
    rw [h, evalAppend, ih]
    rcases x with ⟨x, _ | _⟩ <;> simp [evalWord, signed]

/-- Each balance or padding block is short and null, including inverse copies. -/
theorem correctionBlock (η : A → G) (basis : Set (List (A × Bool)))
    (fixed : ∀ v ∈ basis, v.length ≤ 9 ∧ evalWord η v = 1)
    {b : List (A × Bool)}
    (kind : b ∈ basis ∨ (∃ v ∈ basis, b = inverseWord v) ∨
      (∃ x, b = [(x,true),(x,false)])) :
    b.length ≤ 9 ∧ evalWord η b = 1 := by
  rcases kind with h | ⟨v, hv, rfl⟩ | ⟨x, rfl⟩
  · exact fixed _ h
  · have ⟨hl, he⟩ := fixed _ hv
    exact ⟨by simpa [inverseWord], by rw [evalInverseWord, he, inv_one]⟩
  · exact ⟨by simp, padPair η x⟩

theorem blocksNull (η : A → G) (blocks : List (List (A × Bool)))
    (hb : ∀ b ∈ blocks, evalWord η b = 1) :
    evalWord η blocks.flatten = 1 := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatten_cons, evalAppend, hb b (by simp), one_mul]
    exact ih (fun c hc => hb c (by simp [hc]))

/-- Recover the initial word relation by removing the balancing suffix. -/
theorem unpadNull (η : A → G) (w : List (A × Bool)) (blocks : List (List (A × Bool)))
    (hb : ∀ b ∈ blocks, evalWord η b = 1)
    (hw : evalWord η (w ++ blocks.flatten) = 1) : evalWord η w = 1 := by
  rwa [evalAppend, blocksNull η blocks hb, mul_one] at hw

/-- Each start of a suffix block tests a null word, given the whole cycle and
    the component words. No bound on the number of blocks enters the claim. -/
theorem resetNull (η : A → G) (w : List (A × Bool)) (p s : List (List (A × Bool)))
    (a : ℕ → G)
    (hb : ∀ b ∈ p ++ s, evalWord η b = 1)
    (hr : ∀ k, (hk : k < (w ++ (p ++ s).flatten).length) →
      a (k+1) = a k * signed η (w ++ (p ++ s).flatten)[k])
    (cl : a (w ++ (p ++ s).flatten).length = a 0) :
    (a 0)⁻¹ * a (w.length + p.flatten.length) = 1 := by
  have hw := unpadNull η w (p ++ s) hb (cycleNull _ _ _ hr cl)
  have hh := integrate η (w ++ (p ++ s).flatten) a hr
    (i := w.length + p.flatten.length) (by simp [List.flatten_append])
  rw [List.flatten_append, List.take_length_add_append, List.take_left, evalAppend,
      hw, blocksNull η p (fun b h => hb _ (List.mem_append_left s h))] at hh
  rw [hh, one_mul, mul_one, inv_mul_cancel]

/-- Every position strictly past the raw word lies in a nonempty block.
    The left cut is a proper interior reset, including for the last position. -/
theorem suffixCover (w : List A) (blocks : List (List A))
    (hw : 0 < w.length) (hb : ∀ b ∈ blocks, b.length ≤ 9)
    {i : ℕ} (lo : w.length < i) (hi : i ≤ (w ++ blocks.flatten).length) :
    ∃ p b s, blocks = p ++ b :: s ∧ 0 < w.length + p.flatten.length ∧
      w.length + p.flatten.length < i ∧
      i ≤ w.length + p.flatten.length + b.length ∧ b.length ≤ 9 := by
  induction blocks generalizing w with
  | nil => simp at hi; omega
  | cons b bs ih =>
    by_cases h : i ≤ w.length + b.length
    · exact ⟨[], b, bs, rfl, by simpa, by simpa, by simpa, hb _ (by simp)⟩
    have h' : (w ++ b).length < i := by rw [List.length_append]; omega
    obtain ⟨p, c, s, e, _, left, right, cap⟩ :=
      ih (w ++ b) (by simp; omega) (fun c hc => hb _ (by simp [hc])) h'
        (by simpa [List.flatten_cons] using hi)
    simp only [List.length_append] at left right
    refine ⟨b :: p, c, s, by simp [e], ?_, ?_, ?_, cap⟩ <;>
      simp only [List.flatten_cons, List.length_append] <;> omega

end Switch.Tagged
