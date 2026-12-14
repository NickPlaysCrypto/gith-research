import DimerTransfer.Lattice

/-! A projected matching fixes all doubled edges and isolated vertices.
Single edges carry bits. At each common vertex the two incident bits
differ by a prescribed XOR. In a bipartite base an alternating assignment
exists on every projected path or even cycle. -/
noncomputable section
open Finset
open scoped Classical
namespace DimerTransfer

def assignments {n : ℕ} (touch : Fin n → Fin n → Prop) (rhs : Fin n → Fin n → Bool) :
    Finset (Fin n → Bool) :=
  univ.filter fun f => ∀ i j, touch i j → (f i ^^ f j) = rhs i j

lemma xor_translate (a b c d e f : Bool) (h : (a ^^ b) = (c ^^ d)) :
    ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) = (e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- A single reference lift translates all twisted solutions injectively
into alternating assignments. If there is no reference lift the fiber is empty. -/
theorem fiber_le {n : ℕ} (touch : Fin n → Fin n → Prop) (rhs : Fin n → Fin n → Bool)
    (color : Fin n → Bool) (hc : ∀ i j, touch i j → (color i ^^ color j) = true) :
    (assignments touch rhs).card ≤ (assignments touch (fun _ _ => true)).card := by
  by_cases h : (assignments touch rhs).Nonempty
  · obtain ⟨a,ha⟩ := h
    have href := (mem_filter.mp ha).2
    refine card_le_card_of_injOn (fun x i => x i ^^ a i ^^ color i) ?_ ?_
    · intro x hx
      have hsol := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, fun i j hij => ?_⟩
      exact (xor_translate _ _ _ _ _ _ ((hsol i j hij).trans (href i j hij).symm)).trans
        (hc i j hij)
    · intro x _ y _ he
      funext i
      have hi : (x i ^^ a i ^^ color i) = (y i ^^ a i ^^ color i) := congrFun he i
      cases ha' : a i <;> cases hc' : color i <;> simpa [ha', hc'] using hi
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

structure Fiber where
  n : ℕ
  touch : Fin n → Fin n → Prop
  rhs : Fin n → Fin n → Bool
  color : Fin n → Bool
  alternating : ∀ i j, touch i j → (color i ^^ color j) = true
  weight : ℝ
  nonneg : 0 ≤ weight

def lifted (f : Fiber) : ℝ := f.weight * (assignments f.touch f.rhs).card
def ordered (f : Fiber) : ℝ := f.weight * (assignments f.touch (fun _ _ => true)).card

/-- The geometric input is a decomposition by the same projected
configurations and weights on the two sides. -/
def CoverStep (down up : ℝ) : Prop :=
  ∃ (k : ℕ) (f : Fin k → Fiber),
    up = ∑ i, lifted (f i) ∧ down^2 = ∑ i, ordered (f i)

theorem cover_step {down up : ℝ} (h : CoverStep down up) : 0 ≤ up ∧ up ≤ down^2 := by
  obtain ⟨k,f,hu,hd⟩ := h
  rw [hu, hd]
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (f i).nonneg (Nat.cast_nonneg _)
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (f i).nonneg
    exact_mod_cast fiber_le (f i).touch (f i).rhs (f i).color (f i).alternating

def Tower (m : ℕ) (down up : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, b 0 = down ∧ b m = up ∧ ∀ i < m, CoverStep (b i) (b (i+1))

theorem tower_bound {m : ℕ} {down up : ℝ} (hd : 0 ≤ down) (h : Tower m down up) :
    up ≤ down^(2^m) := by
  obtain ⟨b,h₀,h₁,hs⟩ := h
  have aux (i : ℕ) (hi : i ≤ m) : 0 ≤ b i ∧ b i ≤ down^(2^i) := by
    induction i with
    | zero => simpa [h₀] using hd
    | succ i ih =>
      obtain ⟨hpos,hbound⟩ := ih (by omega)
      obtain ⟨hn,he⟩ := cover_step (hs i hi)
      rw [pow_succ, pow_mul]
      exact ⟨hn, he.trans (pow_le_pow_left₀ hpos hbound _)⟩
  exact h₁ ▸ (aux m le_rfl).2

end DimerTransfer
