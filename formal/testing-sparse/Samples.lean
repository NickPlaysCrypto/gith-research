import Packed
open Finset
namespace GroupCutoff.Strategy.Sparse

def point (cs : List ℕ) (j : ℕ) : Points :=
  (range cs.length).filter (fun i => bit (At cs i) j = true)

def combine : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, r => (if r % 2 == 1 then c else 0) ||| combine cs (r >>> 1)

theorem combine_hit (cs : List ℕ) (r j : ℕ) :
    bit (combine cs r) j = true ↔ Hit (point cs j) r := by
  simp only [Hit,point,mem_filter,mem_range]
  induction cs generalizing r with
  | nil => simp [bit,combine]
  | cons c cs ih =>
    have e : bit (combine (c::cs) r) j = true ↔
        (bit c j = true ∧ r.testBit 0 = true) ∨ bit (combine cs (r >>> 1)) j = true := by
      simp only [bit,combine,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_zero]
      by_cases t : r % 2 = 1 <;> simp [t]
    rw [e,ih]
    simp only [List.length_cons,Nat.testBit_shiftRight]
    constructor
    · rintro (⟨a,b⟩|⟨i,⟨m,t⟩,k⟩)
      · exact ⟨0,⟨Nat.succ_pos _,a⟩,b⟩
      · exact ⟨i+1,⟨by omega,t⟩,by rwa [add_comm]⟩
    · rintro ⟨i,⟨m,t⟩,k⟩
      cases i with
      | zero => exact Or.inl ⟨t,k⟩
      | succ i => exact Or.inr ⟨i,⟨by omega,t⟩,by rwa [add_comm]⟩

def total : List ℕ → ℕ
  | [] => 0
  | c::cs => c + total cs

theorem sum_at (cs : List ℕ) : total cs = ∑ i ∈ range cs.length, At cs i := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    rw [List.length_cons,sum_range_succ',total,ih,add_comm]
    rfl

theorem weights (m : ℕ) (cs : List ℕ) (ok : ∀ c ∈ cs, c &&& grid m = c) :
    total cs = mass m (fun j => (point cs j).card) := by
  rw [sum_at]
  have e (i : ℕ) (hi : i ∈ range cs.length) :
      At cs i = mass m (fun j => if bit (At cs i) j then 1 else 0) := by
    rw [← pack]
    have lt := mem_range.mp hi
    have k : At cs i ∈ cs := by simp [At,List.getElem?_eq_getElem lt]
    exact (ok _ k).symm
  rw [sum_congr rfl e]
  simp only [mass,point,card_filter,mul_sum]
  exact sum_comm

/-- In each column, compare row j with row j+1 in parallel.
The first site is the most significant bit of a sample's code. -/
def rising : List ℕ → ℕ
  | [] => 0
  | c::cs =>
    let y := c >>> 16
    let flip := c ^^^ y
    let z := rising cs
    (flip &&& y) ||| (z ^^^ (z &&& flip))

def code : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, j => (if bit c j then 2^cs.length else 0) + code cs j

theorem code_lt (cs : List ℕ) (j : ℕ) : code cs j < 2^cs.length := by
  induction cs with
  | nil => simp [code]
  | cons c cs ih =>
    rw [code,List.length_cons,pow_succ]
    split <;> omega

theorem increasing (cs : List ℕ) (j : ℕ) (ok : bit (rising cs) j = true) :
    code cs j < code cs (j+1) := by
  induction cs with
  | nil => simp [bit,rising] at ok
  | cons c cs ih =>
    have a := code_lt cs j
    have b := code_lt cs (j+1)
    have eq : bit (c >>> 16) j = bit c (j+1) := by
      simp [bit,Nat.testBit_shiftRight,Nat.mul_succ,add_comm]
    have e : bit (rising (c::cs)) j =
        (((bit c j ^^ bit c (j+1)) && bit c (j+1)) ||
        (bit (rising cs) j ^^ (bit (rising cs) j && (bit c j ^^ bit c (j+1))))) := by
      rw [← eq]
      simp only [bit,rising,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and]
    rw [e] at ok
    cases h : bit c j <;> cases t : bit c (j+1) <;> simp [code,h,t] at ok ⊢ <;>
      first | exact ih ok | omega

theorem same_code (cs : List ℕ) (j k : ℕ)
    (eq : ∀ i < cs.length, bit (At cs i) j = bit (At cs i) k) :
    code cs j = code cs k := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have e : bit c j = bit c k := eq 0 (Nat.succ_pos _)
    rw [code,code,e,ih (fun i hi => eq (i+1) (Nat.succ_lt_succ hi))]

def samples (w : State) (m : ℕ) (cs : List ℕ) : Bool :=
  cs.length == w.n && decide (w.n < 65536) && decide (w.d < 65536) &&
  cs.all (fun c => (c &&& grid m) == c) && total cs == grid m * w.d &&
  (rising cs &&& grid (m-1)) == grid (m-1) &&
  w.rows.all (fun r => combine cs r == grid m)

structure Valid (w : State) (m : ℕ) (cs : List ℕ) : Prop where
  size : cs.length = w.n
  live : ∀ j < m, Live w (point cs j)
  uniq : Set.InjOn (point cs) (range m : Set ℕ)

theorem sample_ok {w : State} {m : ℕ} {cs : List ℕ} (ok : samples w m cs) :
    Valid w m cs := by
  simp only [samples,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨len,lim⟩,small⟩,sub⟩,tot⟩,ord⟩,hits⟩ := ok
  rw [weights m cs sub,← constant_mass] at tot
  have bound (j : ℕ) : (point cs j).card < 65536 := by
    have le := card_le_card (show point cs j ⊆ range cs.length from filter_subset ..)
    rw [card_range,len] at le
    exact lt_of_le_of_lt le lim
  refine ⟨len,?_,?_⟩
  · intro j hj
    refine ⟨by rw [← len];exact filter_subset ..,same_digits bound (fun _ => small) tot j hj,?_⟩
    intro r hr
    rw [← combine_hit,hits r hr,grid_bit,decide_eq_true_eq]; exact hj
  · have step (j : ℕ) (hj : j+1 < m) : code cs j < code cs (j+1) := by
      apply increasing
      have a := congrArg (fun x => bit x j) ord
      have b : bit (grid (m-1)) j = true := by rw [grid_bit,decide_eq_true_eq];omega
      have t : bit (rising cs &&& grid (m-1)) j = true := a.trans b
      rw [bit,Nat.testBit_and,Bool.and_eq_true] at t
      exact t.1
    have strict : ∀ i j, i < j → j < m → code cs i < code cs j := by
      intro i j
      induction j with
      | zero => omega
      | succ j ih =>
        intro lt hj
        by_cases e : i = j
        · subst i;exact step j hj
        · exact (ih (by omega) (by omega)).trans (step j hj)
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    have eq : code cs i = code cs j := by
      apply same_code
      intro k hk
      have u : k ∈ point cs i ↔ k ∈ point cs j := by rw [e]
      simp [point,hk] at u
      exact u
    rcases lt_trichotomy i j with h|h|h
    · exact absurd eq (strict i j h b).ne
    · exact h
    · exact absurd eq.symm (strict j i h a).ne

end GroupCutoff.Strategy.Sparse
