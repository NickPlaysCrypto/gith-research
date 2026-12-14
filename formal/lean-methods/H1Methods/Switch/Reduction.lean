import H1Methods.Switch.Gap
import Mathlib.Computability.Halting

/-!
# Computability transfer for the pulse gap

The source predicate, the promised set of target codes and the group pair
assigned to each code are parameters. Only the map on codes needs to be
computable. The concrete realization of a hard family is a separate input.
-/

noncomputable section
namespace Switch.Reduction

universe u v

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A partial algorithm that halts and meets its specification on all promised
inputs. Its behavior elsewhere is unrestricted. -/
def Solves (Q : β → Prop) (spec : β → γ → Prop) : Prop :=
  ∃ F : β →. γ, Partrec F ∧ ∀ b, Q b → ∃ z ∈ F b, spec b z

theorem solves_of_total {Q : β → Prop} {spec : β → γ → Prop}
    {F : β → γ} (hf : Computable F) (h : ∀ b, Q b → spec b (F b)) :
    Solves Q spec :=
  ⟨_, hf.partrec, fun b hb => ⟨F b, Part.mem_some _, h b hb⟩⟩

/-- The composite is total because the reduction only issues promised queries. -/
theorem computable_of_promised {P : α → Prop} {Q : β → Prop} {spec : β → γ → Prop}
    {code : α → β} (hc : Computable code) (hq : ∀ a, Q (code a))
    {test : γ → Prop} (ht : ComputablePred test)
    (correct : ∀ a z, spec (code a) z → (test z ↔ P a))
    (alg : Solves Q spec) : ComputablePred P := by
  obtain ⟨F, hf, halts⟩ := alg
  choose g hm hs using fun a => halts (code a) (hq a)
  have hg : Computable g := (hf.comp hc).of_eq_tot hm
  obtain ⟨dt, htest⟩ := ht
  have hp : ComputablePred (fun a => test (g a)) :=
    ⟨fun a => dt (g a), htest.comp hg⟩
  exact hp.of_eq (fun a => correct a _ (hs a))

/-- A signed rational encoded by three naturals. It represents (a - b)/(c + 1). -/
abbrev Ratio := ℕ × ℕ × ℕ

def decode (z : Ratio) : ℝ := ((z.1 : ℝ) - z.2.1) / ((z.2.2 : ℝ) + 1)

theorem decode_lt_half (z : Ratio) :
    decode z < 1 / 2 ↔ 2 * z.1 < 2 * z.2.1 + (z.2.2 + 1) := by
  have hd : 0 < (z.2.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) z.2.2]
  rw [decode, div_lt_iff₀ hd, ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem ratio_primitive : PrimrecPred (fun z => decode z < 1 / 2) := by
  have h : PrimrecPred (fun z : Ratio => 2 * z.1 < 2 * z.2.1 + (z.2.2 + 1)) :=
    Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
  exact h.of_eq fun z => (decode_lt_half z).symm

theorem ratio_threshold : ComputablePred (fun z => decode z < 1 / 2) :=
  ratio_primitive.computablePred

/-- A reduction to the isomorphism question for the middle groups.
No distance or algorithm for the target occurs in these hypotheses. -/
structure Realizes (P : α → Prop) (Q : β → Prop)
    (G : β → Type u) (H : β → Type v) [∀ b, Group (G b)] [∀ b, Group (H b)] where
  code : α → β
  computable : Computable code
  promised : ∀ a, Q (code a)
  recognizes : ∀ a, Nonempty (G (code a) ≃* H (code a)) ↔ P a

variable {P : α → Prop} {Q : β → Prop}
variable {G : β → Type u} {H : β → Type v} [∀ b, Group (G b)] [∀ b, Group (H b)]

theorem no_exact (r : Realizes P Q G H) (hard : ¬ ComputablePred P) :
    ¬ Solves Q (fun b (n : ℕ) => (n : ℝ) = Gap.distance (G b) (H b)) := by
  have ht : ComputablePred (fun n : ℕ => n = 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  intro alg
  apply hard
  refine computable_of_promised r.computable r.promised ht ?_ alg
  intro a n hn
  change (n : ℝ) = Gap.distance (G (r.code a)) (H (r.code a)) at hn
  rw [← r.recognizes a, ← Gap.distance_eq_zero_iff, ← hn]
  exact Nat.cast_eq_zero.symm

/-- Any output representation with a computable strict half-threshold suffices. -/
theorem no_approx_with_threshold (r : Realizes P Q G H) (hard : ¬ ComputablePred P)
    (value : γ → ℝ) (threshold : ComputablePred (fun z => value z < 1 / 2)) :
    ¬ Solves Q (fun b z => |value z - Gap.distance (G b) (H b)| < 1 / 2) := by
  intro alg
  apply hard
  refine computable_of_promised r.computable r.promised threshold ?_ alg
  intro a z hz
  exact (Gap.half_gap _ _ _ hz).trans (r.recognizes a)

/-- No partial algorithm can guarantee error strictly below one half on the promise. -/
theorem no_approx (r : Realizes P Q G H) (hard : ¬ ComputablePred P) :
    ¬ Solves Q (fun b z => |decode z - Gap.distance (G b) (H b)| < 1 / 2) :=
  no_approx_with_threshold r hard decode ratio_threshold

open Nat.Partrec (Code)

/-- Specialization to mathlib's undecidable source predicate. -/
theorem no_approx_of_halting (n : ℕ)
    (r : Realizes (fun c : Code => (c.eval n).Dom) Q G H) :
    ¬ Solves Q (fun b z => |decode z - Gap.distance (G b) (H b)| < 1 / 2) :=
  no_approx r (ComputablePred.halting_problem n)

/-- Even with a mere promise, the optimal uniform closed error bound is exactly 1/2. -/
theorem closed_error_iff (r : Realizes P Q G H) (hard : ¬ ComputablePred P) (ε : ℝ) :
    Solves Q (fun b z => |decode z - Gap.distance (G b) (H b)| ≤ ε) ↔ 1 / 2 ≤ ε := by
  constructor
  · rintro ⟨F, hf, h⟩
    by_contra! he
    apply no_approx r hard
    refine ⟨F, hf, ?_⟩
    intro b hb
    obtain ⟨z, hz, he'⟩ := h b hb
    exact ⟨z, hz, lt_of_le_of_lt he' he⟩
  · intro he
    refine solves_of_total (Computable.const (1, 0, 1)) ?_
    intro b _
    have hh : decode (1, 0, 1) = 1 / 2 := by norm_num [decode]
    rw [hh, abs_le]
    rcases Gap.distance_dichotomy (G b) (H b) with h | h <;> constructor <;> linarith

/-- A real-valued output represented by rational enclosures to every requested precision. -/
def IntervalAlgorithm (Q : β → Prop) (value : β → ℝ) : Prop :=
  Solves (fun p : β × ℕ => Q p.1) (fun p (z : Ratio × Ratio) =>
    decode z.1 ≤ value p.1 ∧ value p.1 ≤ decode z.2 ∧
    decode z.2 - decode z.1 ≤ 1 / ((p.2 : ℝ) + 1))

def resolved (z : Ratio × Ratio) : Prop := decode z.2 < 1 / 2 ∨ ¬ decode z.1 < 1 / 2

theorem resolved_primitive : PrimrecPred resolved :=
  (ratio_primitive.comp Primrec.snd).or (ratio_primitive.comp Primrec.fst).not

theorem pullback {p : γ → Prop} {g : α → γ}
    (hp : ComputablePred p) (hg : Computable g) : ComputablePred (fun a => p (g a)) := by
  obtain ⟨dt, ht⟩ := hp
  exact ⟨fun a => dt (g a), ht.comp hg⟩

/-- Adaptive precision suffices even if the approximation has no uniform slack
below 1/2. Search for the first interval that resolves the threshold. -/
theorem no_interval_approx (r : Realizes P Q G H) (hard : ¬ ComputablePred P)
    (value : β → ℝ) (acc : ∀ b, Q b → |value b - Gap.distance (G b) (H b)| < 1 / 2) :
    ¬ IntervalAlgorithm Q value := by
  classical
  rintro ⟨F, hf, h⟩
  apply hard
  choose g hmem hspec using fun p : α × ℕ => h (r.code p.1, p.2) (r.promised p.1)
  have hg : Computable g :=
    (hf.comp ((r.computable.comp Computable.fst).pair Computable.snd)).of_eq_tot hmem
  let done (x : α) (n : ℕ) := resolved (g (x, n))
  have hdone : ComputablePred (fun p : α × ℕ => done p.1 p.2) :=
    pullback resolved_primitive.computablePred hg
  have hex : ∀ x, ∃ n, done x n := by
    intro x
    have hacc := acc _ (r.promised x)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hacc)
    refine ⟨n, ?_⟩
    obtain ⟨hl, hu, hw⟩ := hspec (x, n)
    change decode (g (x, n)).1 ≤ value (r.code x) at hl
    change value (r.code x) ≤ decode (g (x, n)).2 at hu
    change decode (g (x, n)).2 - decode (g (x, n)).1 ≤ 1 / ((n : ℝ) + 1) at hw
    have hu' := le_abs_self (value (r.code x) - Gap.distance (G (r.code x)) (H (r.code x)))
    have hl' := neg_le_abs (value (r.code x) - Gap.distance (G (r.code x)) (H (r.code x)))
    rcases Gap.distance_dichotomy (G (r.code x)) (H (r.code x)) with hz | ho
    · exact Or.inl (by linarith : decode (g (x, n)).2 < 1 / 2)
    · exact Or.inr (by linarith : ¬ decode (g (x, n)).1 < 1 / 2)
  have hfind := Computable.find (P := done) hdone hex
  have ht := pullback ratio_threshold (Computable.snd.comp (hg.comp (Computable.id.pair hfind)))
  apply ht.of_eq
  intro x
  let n := Nat.find (hex x)
  obtain ⟨hl, hu, _⟩ := hspec (x, n)
  have hres : resolved (g (x, n)) := Nat.find_spec (hex x)
  change decode (g (x, n)).2 < 1 / 2 ↔ P x
  rw [← r.recognizes x, ← Gap.half_gap _ _ _ (acc _ (r.promised x))]
  exact ⟨fun hlt => lt_of_le_of_lt hu hlt,
    fun hlt => hres.resolve_right (not_not.mpr (lt_of_le_of_lt hl hlt))⟩

end Switch.Reduction
