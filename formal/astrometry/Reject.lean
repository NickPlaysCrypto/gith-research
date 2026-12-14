import Mathlib

/- A small exclusion certificate. Rows are normalized so the claimed sign is
negative. At a nonnegative scale, two retained rows imply one half-line.
One impossible half-line or two conflicting half-lines force an omission. -/
namespace Reversal

structure Row where
  y : ℤ
  v : ℤ
  r : ℤ

def fits (d : Row) (a g : ℝ) := |(d.y : ℝ) - g - a*d.v| ≤ (d.r : ℝ)
def dy (p q : Row) := p.y - q.y - p.r - q.r
def dv (p q : Row) := p.v - q.v

theorem project {a g : ℝ} {p q : Row} (hp : fits p a g) (hq : fits q a g) :
    (dy p q : ℝ) ≤ a * (dv p q : ℝ) := by
  unfold dy dv
  push_cast
  linarith only [(abs_le.mp hp).2, (abs_le.mp hq).1]

def emptyPair (p q : Row) : Bool := decide (0 < dy p q ∧ dv p q ≤ 0)
def emptyFour (p q u v : Row) : Bool :=
  decide (0 < dv p q ∧ dv u v < 0 ∧ dy p q * dv u v < dy u v * dv p q)

theorem two {a g : ℝ} {p q : Row} (ha : 0 ≤ a) (bad : emptyPair p q = true)
    (hp : fits p a g) (hq : fits q a g) : False := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true bad
  have b : 0 < (dy p q : ℝ) := by exact_mod_cast h₁
  have c : (dv p q : ℝ) ≤ 0 := by exact_mod_cast h₂
  exact (not_lt_of_ge ((project hp hq).trans (mul_nonpos_of_nonneg_of_nonpos ha c))) b

theorem four {a g : ℝ} {p q u v : Row} (bad : emptyFour p q u v = true)
    (hp : fits p a g) (hq : fits q a g) (hu : fits u a g) (hv : fits v a g) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true bad
  have b : 0 < (dv p q : ℝ) := by exact_mod_cast h₁
  have c : (dv u v : ℝ) < 0 := by exact_mod_cast h₂
  have d : (dy p q : ℝ)*dv u v < (dy u v : ℝ)*dv p q := by exact_mod_cast h₃
  linarith only [d,mul_le_mul_of_nonpos_right (project hp hq) c.le,
    mul_le_mul_of_nonneg_right (project hu hv) b.le]

inductive Tree where
  | done
  | pair (i j : ℕ) (x y : Tree)
  | quad (i j k l : ℕ) (x y z w : Tree)

def row (t : List Row) (i : ℕ) := t.getD i ⟨0,0,0⟩
def fresh (t : List Row) (s : List ℕ) (i : ℕ) := decide (i < t.length ∧ i ∉ s)
def check (t : List Row) : Tree → List ℕ → ℕ → Bool
  | .done, _, _ => false
  | .pair i j x y, s, d =>
      fresh t s i && fresh t s j && emptyPair (row t i) (row t j) &&
      (d == 0 || (check t x (i::s) (d-1) && check t y (j::s) (d-1)))
  | .quad i j k l x y z w, s, d =>
      fresh t s i && fresh t s j && fresh t s k && fresh t s l &&
      emptyFour (row t i) (row t j) (row t k) (row t l) &&
      (d == 0 || (check t x (i::s) (d-1) && check t y (j::s) (d-1) &&
        check t z (k::s) (d-1) && check t w (l::s) (d-1)))

def feasible (t : List Row) (s : List ℕ) (d : ℕ) (a g : ℝ) :=
  ∃ excluded : Finset ℕ, excluded.card ≤ d ∧ ∀ i, fresh t s i = true → i ∉ excluded → fits (row t i) a g

theorem force {t : List Row} {s : List ℕ} {d i : ℕ} {a g : ℝ} {excluded : Finset ℕ}
    (card : excluded.card ≤ d) (keep : ∀ i, fresh t s i = true → i ∉ excluded → fits (row t i) a g)
    (hi : fresh t s i = true)
    (branch : d = 0 ∨ ¬ feasible t (i::s) (d-1) a g) : fits (row t i) a g := by
  by_cases mem : i ∈ excluded
  · have h := Finset.card_pos.mpr ⟨i,mem⟩
    rcases branch with rfl|reject
    · omega
    exfalso
    apply reject
    refine ⟨excluded.erase i, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem mem]
      omega
    intro j hj hn
    simp [fresh] at hj
    apply keep j (by simp [fresh,hj])
    exact fun h' => hn (Finset.mem_erase.mpr ⟨hj.2.1,h'⟩)
  · exact keep i hi mem

theorem sound (t : List Row) (tree : Tree) (s : List ℕ) (d : ℕ)
    (a g : ℝ) (ha : 0 ≤ a) (cert : check t tree s d = true) :
    ¬ feasible t s d a g := by
  induction tree generalizing s d with
  | done => simp [check] at cert
  | pair i j x y ix iy =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at cert
    obtain ⟨⟨⟨hi,hj⟩,bad⟩,kids⟩ := cert
    rintro ⟨o,c,h⟩
    apply two ha bad (g := g)
    · exact force c h hi (kids.imp_right (fun b => ix _ _ b.1))
    · exact force c h hj (kids.imp_right (fun b => iy _ _ b.2))
  | quad i j k l x y z w ix iy iz iw =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at cert
    obtain ⟨⟨⟨⟨⟨hi,hj⟩,hk⟩,hl⟩,bad⟩,kids⟩ := cert
    rintro ⟨o,c,h⟩
    apply four bad (a := a) (g := g)
    · exact force c h hi (kids.imp_right (fun b => ix _ _ b.1.1.1))
    · exact force c h hj (kids.imp_right (fun b => iy _ _ b.1.1.2))
    · exact force c h hk (kids.imp_right (fun b => iz _ _ b.1.2))
    · exact force c h hl (kids.imp_right (fun b => iw _ _ b.2))


structure Witness where
  num : ℤ
  off : ℤ
  den : ℤ
  dropped : List ℕ

def valid (t : List Row) (d : ℕ) (w : Witness) : Bool :=
  decide (0 < w.den ∧ w.dropped.length ≤ d) &&
  (List.range t.length).all (fun i => decide (i ∈ w.dropped ∨
    |w.den * (row t i).y - w.off - w.num * (row t i).v| ≤ w.den * (row t i).r))

theorem attain (t : List Row) (d : ℕ) (w : Witness) (h : valid t d w = true) :
    feasible t [] d ((w.num:ℝ)/w.den) ((w.off:ℝ)/w.den) := by
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨hp,hc⟩ := h
  obtain ⟨hd,hn⟩ := of_decide_eq_true hp
  refine ⟨w.dropped.toFinset, (w.dropped.toFinset_card_le.trans hn), ?_⟩
  intro i hi keep
  have hi' := (of_decide_eq_true hi).1
  have hh := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_range.mpr hi'))
  have he := Int.cast_le (R := ℝ) |>.mpr (hh.resolve_left (by simpa using keep))
  push_cast at he
  have pos : (0:ℝ) < w.den := by exact_mod_cast hd
  unfold fits
  rw [abs_le] at he ⊢
  constructor <;> field_simp <;> linarith only [he]

def certified (t : List Row) (d : ℕ) :=
  (∃ a g, feasible t [] d a g) ∧ ∀ a g, feasible t [] d a g → a < 0

theorem certify (t : List Row) (d : ℕ) (w : Witness) (tree : Tree)
    (yes : valid t d w = true) (no : check t tree [] d = true) : certified t d := by
  refine ⟨⟨_,_,attain t d w yes⟩, ?_⟩
  intro a g h
  exact lt_of_not_ge (fun ha => sound t tree [] d a g ha no h)

end Reversal
